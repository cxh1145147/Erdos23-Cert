"""Compile exactly the local imports of TowerTheorem, without cached local oleans.

Run from the distribution: python n5/verify_lean.py --jobs 2 [--fresh]
Install the pinned mathlib cache first (cd lean && lake exe cache get).
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
MAIN = 'Erdos23.TowerTheorem'
EXPECTED = {'Erdos23.N5.hasCut25', 'Erdos23.N5.delete25',
            'Erdos23.erdos_23_n5', 'Erdos23.erdos_23_n5_sharp',
            'Erdos23.erdos_23_tight_all'}
EXPECTED_NUMBERS = {
    'Erdos23.N5.Tower.Numbers.label_counts': '[propext, Classical.choice, Quot.sound]',
    'Erdos23.N5.Tower.Numbers.four_step_count': '[propext, Classical.choice, Quot.sound]',
    'Erdos23.N5.Tower.Numbers.two_step_count': '[propext, Classical.choice, Quot.sound]',
    'Erdos23.N5.Tower.Numbers.rule_counts': '[propext]',
    'Erdos23.N5.Tower.Numbers.extrema': '[propext, Quot.sound]',
}
FORBIDDEN_RE = re.compile(
    r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe|'
    r'sorryAx|ofReduceBool|trustCompiler)\b|decide\s*\+native'
)

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def source(name):
    return LEAN/(name.replace('.', '/')+'.lean')

def canonical_source(name):
    return (
        source(name)
        .read_text(encoding='utf-8-sig')
        .replace('\r\n', '\n')
        .replace('\r', '\n')
        .encode('utf-8')
    )

def strip_lean_comments(text):
    out = []
    i, n = 0, len(text)
    block, in_line, in_str = 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ''
        if in_line:
            if ch == '\n':
                in_line = False
                out.append(ch)
            i += 1
            continue
        if block > 0:
            if ch == '/' and nxt == '-':
                block += 1
                i += 2
                continue
            if ch == '-' and nxt == '/':
                block -= 1
                out.append(' ')
                i += 2
                continue
            if ch == '\n':
                out.append(ch)
            i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == '\\' and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '-' and nxt == '-':
            in_line = True
            i += 2
            continue
        if ch == '/' and nxt == '-':
            block = 1
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return ''.join(out)

def modules():
    """List just the transitive local imports, in topological order."""
    graph = {}
    stack = set()
    def visit(name):
        if name in graph:
            return
        require(name not in stack, 'cyclic imports: '+name)
        stack.add(name)
        s = source(name).read_text(encoding='utf-8-sig')
        deps = re.findall(r'^import (Erdos23[.][A-Za-z0-9_.]+)\s*$',s,re.M)
        clean = strip_lean_comments(s)
        m = FORBIDDEN_RE.search(clean)
        if m is not None:
            require(False, f'unexpected proof shortcut ({m.group(0)}) in {name}')
        for x in deps:
            visit(x)
        stack.remove(name)
        graph[name] = set(deps)
    visit(MAIN)
    return graph

def _peak_rss_mb_windows(proc):
    if os.name != 'nt':
        return None
    import ctypes
    from ctypes import wintypes
    class PROCESS_MEMORY_COUNTERS(ctypes.Structure):
        _fields_ = [
            ('cb', wintypes.DWORD),
            ('PageFaultCount', wintypes.DWORD),
            ('PeakWorkingSetSize', ctypes.c_size_t),
            ('WorkingSetSize', ctypes.c_size_t),
            ('QuotaPeakPagedPoolUsage', ctypes.c_size_t),
            ('QuotaPagedPoolUsage', ctypes.c_size_t),
            ('QuotaPeakNonPagedPoolUsage', ctypes.c_size_t),
            ('QuotaNonPagedPoolUsage', ctypes.c_size_t),
            ('PagefileUsage', ctypes.c_size_t),
            ('PeakPagefileUsage', ctypes.c_size_t),
        ]
    pmc = PROCESS_MEMORY_COUNTERS()
    pmc.cb = ctypes.sizeof(pmc)
    ok = ctypes.windll.psapi.GetProcessMemoryInfo(
        int(proc._handle), ctypes.byref(pmc), pmc.cb
    )
    if ok:
        return round(pmc.PeakWorkingSetSize / (1024 * 1024), 1)
    return None

def _resolve_elan_tool(name, env):
    try:
        p = subprocess.run(
            ['elan', 'which', name], cwd=LEAN, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            encoding='utf-8', errors='replace'
        )
        if p.returncode == 0 and p.stdout.strip() and Path(p.stdout.strip()).is_file():
            return p.stdout.strip()
    except OSError:
        pass
    return name

def run_measured(args, cwd=LEAN, env=None):
    resolved = list(args)
    if resolved and resolved[0] in ('lean', 'leanchecker'):
        resolved[0] = _resolve_elan_tool(resolved[0], env)
    started = time.monotonic()
    proc = subprocess.Popen(
        resolved, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding='utf-8', errors='replace'
    )
    out, _ = proc.communicate()
    peak_mb = _peak_rss_mb_windows(proc)
    elapsed = round(time.monotonic() - started, 1)
    require(proc.returncode == 0, f'failed ({proc.returncode}): {args}\n{out[-6000:]}')
    return out, elapsed, peak_mb

def run(args, cwd=LEAN, env=None):
    out, _, _ = run_measured(args, cwd=cwd, env=env)
    return out

def make_env(dep, out):
    for name in ['lake-manifest.json','lean-toolchain','lakefile.toml']:
        require((LEAN/name).read_bytes()==(dep/name).read_bytes(), 'dependency mismatch: '+name)
    # Only allow dependency directories. Neither the project build nor any
    # caller-provided search path is in the source compilation environment.
    env = os.environ.copy()
    for k in ('LEAN_PATH','LEAN_SRC_PATH'):
        env.pop(k,None)
    env['LEAN_NUM_THREADS']='1'
    packages=json.loads((dep/'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    libs=[]
    for p in packages:
        pkg_dir = dep/'.lake'/'packages'/p['name']
        if 'rev' in p:
            if (pkg_dir/'.git').exists():
                head = subprocess.run(
                    ['git', '-C', str(pkg_dir), 'rev-parse', 'HEAD'],
                    stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                    encoding='utf-8', errors='replace'
                ).stdout.strip()
                require(bool(head), f"unable to read git HEAD for dependency {p['name']}")
                require(head == p['rev'], f"dependency rev mismatch for {p['name']}: {head} != {p['rev']}")
            else:
                print(f"[note] dependency {p['name']} has no .git metadata; skipped rev check", flush=True)
        lib = pkg_dir/'.lake'/'build'/'lib'/'lean'
        if lib.is_dir():
            libs.append(lib)
    require(any((p/'Mathlib').is_dir() for p in libs),'Run lake exe cache get inside the lean folder first')
    require(not any((p/'Erdos23').exists() for p in libs), 'unexpected local modules in a dependency')
    env['LEAN_PATH'] = os.pathsep.join([str(out)]+[str(p.resolve()) for p in libs])
    return env

def build(graph, jobs, out, env):
    started=time.monotonic()
    pending=dict(graph)
    done=set()
    def compile_one(name):
        start = time.monotonic()
        olean = out/(name.replace('.', '/')+'.olean')
        olean.parent.mkdir(exist_ok=True, parents=True)
        args=['lean','-o',str(olean),source(name).relative_to(LEAN).as_posix()]
        log=run(args,env=env)
        require(olean.is_file(), 'missing output for '+name)
        if log:
            olean.with_suffix('.log').write_text(log,encoding='utf-8')
        return round(time.monotonic()-start,1)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running={}
        while pending or running:
            # Start long independent certificate checks as soon as their tables exist.
            ready=[x for x,deps in pending.items() if deps<=done]
            ready.sort(key=lambda x: (0 if 'TowerBundles' in x or 'TowerRows' in x else 1))
            for name in ready[:jobs-len(running)]:
                del pending[name]
                running[pool.submit(compile_one,name)]=name
            require(running,'unresolved import graph')
            for task in wait(running,return_when=FIRST_COMPLETED).done:
                name=running.pop(task)
                dt=task.result()
                done.add(name)
                print(f'[{len(done)}/{len(graph)}] {name} {dt}s',flush=True)
    print('Local source build passed in',round(time.monotonic()-started,1),'seconds.',flush=True)

def verify_audit(env):
    log, dt, peak = run_measured(['lean','AuditNine.lean'],env=env)
    print(log,end='',flush=True)
    actual=[x for x in log.splitlines() if 'depends on axioms:' in x]
    expected={f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in EXPECTED}
    require(len(actual)==len(expected) and set(actual)==expected,'unexpected axiom audit')
    print(f'AuditNine.lean passed in {dt}s' + (f' (peak RSS {peak} MiB).' if peak is not None else '.'), flush=True)

def verify_numbers(env):
    log, dt, peak = run_measured(['lean','AuditNumbers.lean'],env=env)
    print(log,end='',flush=True)
    actual=[x for x in log.splitlines() if 'depends on axioms:' in x]
    expected={f"'{n}' depends on axioms: {ax}" for n, ax in EXPECTED_NUMBERS.items()}
    require(len(actual)==len(expected) and set(actual)==expected,'unexpected AuditNumbers axiom audit')
    print(f'AuditNumbers.lean passed in {dt}s' + (f' (peak RSS {peak} MiB).' if peak is not None else '.'), flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--dependencies',type=Path,default=LEAN,
                   help='reuse only mathlib and its pinned dependencies in this Lake project')
    p.add_argument('--fresh',action='store_true',help='replay imports and theorem in an empty kernel')
    p.add_argument('--audit-numbers',action='store_true',help='also check AuditNumbers.lean')
    p.add_argument('--cleanup',action='store_true',help='remove the temporary build directory on success')
    args=p.parse_args()
    require(args.jobs>0,'--jobs must be positive')
    graph=modules()
    work=LEAN/'.lake'
    work.mkdir(exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='audit-nine-',dir=work))
    try:
        env=make_env(args.dependencies.resolve(),out)
        print(run(['lean','--version'],env=env).strip())
        git_rev = subprocess.run(
            ['git', '-C', str(ROOT), 'rev-parse', 'HEAD'],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            encoding='utf-8', errors='replace'
        ).stdout.strip()
        if git_rev:
            print('Git HEAD:', git_rev, flush=True)
        print('Local modules:',len(graph),flush=True)
        print('Sources SHA-256 (LF-normalized):',hashlib.sha256(b''.join(
            x.encode()+b'\x00'+canonical_source(x)+b'\x00' for x in sorted(graph))).hexdigest(),flush=True)
        print('Sources SHA-256 (raw bytes):',hashlib.sha256(b''.join(
            x.encode()+b'\x00'+source(x).read_bytes()+b'\x00' for x in sorted(graph))).hexdigest(),flush=True)
        print('New build directory:',out.name,flush=True)
        build(graph,args.jobs,out,env)
        verify_audit(env)
        if args.audit_numbers:
            verify_numbers(env)
        if args.fresh:
            print('Starting leanchecker --fresh',MAIN,flush=True)
            log, dt, peak = run_measured(['leanchecker','--fresh','-v',MAIN],env=env)
            print(log,end='',flush=True)
            require('replaying '+MAIN+' with --fresh' in log,'missing replay confirmation')
            print(f'Fresh kernel replay passed in {dt}s' + (f' (peak RSS {peak} MiB).' if peak is not None else '.'), flush=True)
        print('Verified Erdos23At 5 and Erdos23TightAt 5.',flush=True)
    finally:
        if args.cleanup and out.exists():
            shutil.rmtree(out, ignore_errors=True)

if __name__=='__main__':
    main()
