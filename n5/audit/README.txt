Verification log guide

The five per-module invocations in replay.txt are condensed to the
leanchecker commands, module names and successful exit statuses. They
cover every local module in the closure of TowerTheorem exactly once.
The compiler and leanchecker both use Lean's own kernel.

standalone.log records a new source build using three worker processes.
Only the pinned dependency libraries were reused. Each project module
was compiled in an empty local build tree. The digest before compilation
is SHA-256 of module name, NUL, original bytes, NUL, in sorted name order.

axioms.txt contains the five named results of AuditNine.lean. numbers.txt
contains the additional numerical claims checked in AuditNumbers.lean.
The latter file is deliberately outside the dependency graph of the main
theorem. The other logs record exact Python evaluations and source
regeneration. They are evidence, not inputs to the verification.

The end of standalone.log also records a successful --fresh replay.

The recorded source digest uses the original working-copy line endings.
Git can normalize the Lean sources to LF on checkout. The certificate
and CSV have explicit rules in .gitattributes to preserve their bytes.
