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

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def source(name):
    return LEAN/(name.replace('.', '/')+'.lean')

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
        require(not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',s,re.M),
                'unexpected proof shortcut in '+name)
        for x in deps:
            visit(x)
        stack.remove(name)
        graph[name] = set(deps)
    visit(MAIN)
    return graph

def run(args, cwd=LEAN, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding='utf-8',errors='replace')
    require(p.returncode==0, f'failed ({p.returncode}): {args}\n{p.stdout[-6000:]}')
    return p.stdout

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
    libs=[dep/'.lake'/'packages'/p['name']/'.lake'/'build'/'lib'/'lean' for p in packages]
    libs=[p for p in libs if p.is_dir()]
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
    log=run(['lean','AuditNine.lean'],env=env)
    print(log,end='',flush=True)
    actual=[x for x in log.splitlines() if 'depends on axioms:' in x]
    expected={f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in EXPECTED}
    require(len(actual)==len(expected) and set(actual)==expected,'unexpected axiom audit')

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--dependencies',type=Path,default=LEAN,
                   help='reuse only mathlib and its pinned dependencies in this Lake project')
    p.add_argument('--fresh',action='store_true',help='replay imports and theorem in an empty kernel')
    args=p.parse_args()
    require(args.jobs>0,'--jobs must be positive')
    graph=modules()
    work=LEAN/'.lake'
    work.mkdir(exist_ok=True)
    out=Path(tempfile.mkdtemp(prefix='audit-nine-',dir=work))
    env=make_env(args.dependencies.resolve(),out)
    print(run(['lean','--version'],env=env).strip())
    print('Local modules:',len(graph),flush=True)
    print('Sources SHA-256:',hashlib.sha256(b''.join(
        x.encode()+b'\x00'+source(x).read_bytes()+b'\x00' for x in sorted(graph))).hexdigest(),flush=True)
    print('New build directory:',out.name,flush=True)
    build(graph,args.jobs,out,env)
    verify_audit(env)
    if args.fresh:
        print('Starting leanchecker --fresh',MAIN,flush=True)
        log=run(['leanchecker','--fresh','-v',MAIN],env=env)
        print(log,end='',flush=True)
        require('replaying '+MAIN+' with --fresh' in log,'missing replay confirmation')
        print('Fresh kernel replay passed.',flush=True)
    print('Verified Erdos23At 5 and Erdos23TightAt 5.',flush=True)

if __name__=='__main__':
    main()
