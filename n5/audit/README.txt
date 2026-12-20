Verification log guide

The five per-module invocations in replay.txt are condensed to the
leanchecker commands, module names and successful exit statuses. They
cover every local module in the closure of TowerTheorem exactly once.
The compiler and leanchecker both use Lean's own kernel.

standalone_4bb3d3e.log records the commit-bound clean source build,
AuditNine.lean, AuditNumbers.lean, and leanchecker --fresh replay
executed directly on frozen Lean-source commit 4bb3d3e10d70c798b5f6f661dc853007a1e1f396
using three worker processes, reporting both the LF-normalized canonical
source SHA-256 (defb74c636e8bb58411db8d321c02963ea9f7b0e29ed9d85715c0873dfb30209)
and raw working-copy bytes digest, along with elapsed times (1052.5s build,
4.9s AuditNine, 42.9s AuditNumbers, 2517.1s leanchecker --fresh). Note: in
standalone_4bb3d3e.log the 11.9 MiB RSS figure came from the Windows elan
shim process; direct OS sampling of the child leanchecker.exe process
recorded >= 2834 MiB peak RSS (~2.77 GiB). verify_lean.py has since been
updated to resolve the real toolchain binary via `elan which`.

standalone.log is retained for historical provenance from the original
pre-commit build environment (its raw working-copy digest predates commit
4bb3d3e). Only the pinned dependency libraries were reused in both runs.

axioms.txt contains the five named results of AuditNine.lean. numbers.txt
contains the additional numerical claims checked in AuditNumbers.lean.
The latter file is deliberately outside the dependency graph of the main
theorem. The other logs record exact Python evaluations and source
regeneration. They are evidence, not inputs to the verification.

The end of standalone.log also records a successful --fresh replay.

The recorded source digest uses the original working-copy line endings.
Git can normalize the Lean sources to LF on checkout. The certificate
and CSV have explicit rules in .gitattributes to preserve their bytes.
