# The 25-vertex case of Erdős problem 23

Every triangle-free simple graph on 25 vertices has a bipartite spanning subgraph missing at most 25 edges. The balanced five-cycle blow-up attains the bound. The proof handles all edge counts and vertex degrees at once. It does not rely on an enumeration of triangle-free graphs on 25 vertices or on another case of the conjecture.

The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/23.lean) (pinned commit `91804c04e56b45f7b1a8c398737b9df77a3118d8`) records this case as solved and describes an earlier route. No priority claim is intended. The general conjecture and uniqueness of extremizers are outside the scope of the result.

## Two verification routes

The working directory below is the top of the distribution.

### 1. Read the paper and verify the finite arithmetic

Use Python 3.10 or newer. These commands use the standard library only.

```sh
python n5/exactnine.py n5/nine.json
python n5/coefficients.py
python -O n5/testnine.py
python n5/regenerate.py
```

The first command suffices for the finite verification in the paper. The second evaluates the coefficients in both directions and checks the distributed CSV, including the orbit sizes, the combined cut-plus-single subtotal (`cuts_and_singles`), the pair subtotal, unique maximality at index `0`, and minimality at index `689`. The third checks that eleven malformed or insufficient certificates are rejected with Python assertions disabled. The fourth regenerates the 183 Lean data and check modules in memory and compares them to the distributed files, normalizing line endings. It can instead write the source in a new directory with `--out NEW_DIRECTORY`. Run regeneration without `-O`.

The certificate has SHA-256 `7be9fe2d7b86a1e88f0dc0140c5a1eb4091dc03665ee1aafbad595052f43afed`. Each line of [coefficients.csv](coefficients.csv) gives an index, edge count, automorphism count, number of labellings, cut plus single subtotal, pair subtotal, total and nine adjacency rows. The lowest bit corresponds to vertex 0. Read the large integer columns as exact decimal integers or as text. Spreadsheet programs often round them.

### 2. Check the entire proof in Lean

The source is pinned to Lean 4.35.0 and Mathlib 4.35.0. Install Lean through elan and obtain the dependencies in the usual way. The following direct route needs no Python.

```sh
cd lean
lake exe cache get
lake build Erdos23.TowerTheorem
lake env lean AuditNine.lean
lake env leanchecker -v --fresh Erdos23.TowerTheorem
```

After the Lake build, an optional audit of the numerical table is available with `lake env lean AuditNumbers.lean` in the `lean` directory. It uses kernel reduction again to verify all three rule counts, the two path counts (265,092 and 14,114,905), the 246,348,115 labelled paths from the empty graph, both extreme coefficients and uniqueness of the maximum at index 0. This extra report is separate from the main proof.

The final command asks Lean's kernel to replay the module and its imports in an empty environment. It uses the same kernel as Lean's source checker. It can take substantially longer than the source build.

A memory-conscious alternative after installing the dependencies is to run the following from the top of the distribution.

```sh
python n5/verify_lean.py --jobs 2 --fresh
```

This compiles the transitive local imports in a new directory under `lean/.lake/`, with at most two concurrent compiler processes. It puts only this directory and the pinned library dependencies on the module search path. It checks the direct statements and five axiom lists, then performs the fresh replay. Omit `--fresh` to do just the clean source build and axiom audit. For a cached Lake project elsewhere, `--dependencies PATH_TO_LEAN_FOLDER` reuses dependency libraries after checking that the toolchain, Lake configuration and manifest files agree.

## Statements and trust boundary

[The main source](../lean/Erdos23/TowerTheorem.lean) exposes the following unconditional declarations.

| Declaration | Meaning |
|---|---|
| `Erdos23.N5.hasCut25` | Every triangle-free graph on a 25-element finite type has a cut with at most 25 monochromatic edges. |
| `Erdos23.N5.delete25` | The edge deletion statement on an arbitrary 25-element finite type. |
| `Erdos23.erdos_23_n5` | Exactly the inherited `Erdos23At 5` proposition. |
| `Erdos23.erdos_23_n5_sharp` | The conjunction `Erdos23At 5 ∧ Erdos23TightAt 5`. |

[AuditNine.lean](../lean/AuditNine.lean) also typechecks the expanded upper and lower statements on `Fin 25` and the concrete equality for `blowupC5 5`. Its five axiom reports cover the four declarations above and the inherited `erdos_23_tight_all`. Each lists exactly `propext`, `Classical.choice` and `Quot.sound`.

The proof uses no custom axioms, admissions, native evaluator proofs or externally assumed inequalities. The kernel reduces the finite checks using `decide +kernel`. The integer tables are Lean terms. A bug in the generator could make those checks fail, but does not turn an unchecked table into an assumption of the theorem. The Python route checks the JSON independently. Neither route requires a numerical solver.

## Reading the Lean code

Each file name below is under [lean/Erdos23](../lean/Erdos23), with the suffix `.lean` omitted.

| File group | Main content |
|---|---|
| `TowerSampling`, `TowerEmb` | Ordered samples without replacement, overlapping ordered pairs, labelled embeddings, sums under extension and permutation. |
| `TowerQuadratic`, `TowerColor` | The three nonnegative conditional sums. Evaluating the pair square over ordered quadruples gives the multiplier 116,280. |
| `TowerRoute`, `TowerIndexing`, `TowerMask`, `TowerExpand`, `TowerTransfer` | Explicit two-way reindexing. A simple graph is encoded in rows of stride nine. For an appended vertex its chosen neighbors must be independent. |
| `TowerReach` | An actual tuple from the given graph reaches a terminal with positive embedding count. |
| `TowerWord`, `TowerCheck`, `TowerGate` | Core definitions for pair scores, finite tests and permutation gates. |
| `TowerDigits`, `TowerBlock`, `TowerShift`, `TowerSwap`, `TowerUnpack` | No-carry and digit-permutation proofs for all slots, including unused ones. |
| `TowerPositive`, `TowerJoinScore`, `TowerSeven` | Identify the pair-square sum after two steps. Combine all scores to obtain the nonnegative level-seven sum. |
| `TowerRates`, `TowerFinish` | The checked values at eight positions and the strict contradiction at nine. |
| `TowerTables`, `TowerSound`, `TowerChecked8` | Collect the finite proofs of the small-factor bounds, the packed rows, all routes and the terminal inequalities. |
| `TowerTheorem` | Combine the two inequalities and apply the cut-to-deletion lemma. |

### Conventions for reproducing the encoding

The JSON appends a new vertex at the end. A Lean tuple prepends it at position 0. Each link records the change from that order to the target. In a join the first two exterior vertices are called \(x,y\). The initial order in the Lean tuple is \((y,x,\text{base})\). Its permutation takes these positions to the seven-vertex entry. The seven-bit word used by the arithmetic is read in the order \((\text{base},x,y)\).

* The factor table has 32 rows and 64 columns. The input address for a pair is \((s_x,2s_y+e_{xy})\). Invalid types have value zero. Entries are biased by \(2^{30}\).
* If \(v\) is the reordered mask for \(z\), then \(v\bmod 32\) is its five-bit base mask, and \(\lfloor v/64\rfloor\) is the edge bit for \(yz\). This computes the overlap term on the correct pair.
* The last draw \(t\) uses the address \(2s_t+e_{zt}\) in a 256-slot row. Restricting to the original five positions gives a 64-slot block. Repetition and transpositions recover the full permuted row.
* Each two-step history contributes its own \(2^{84}\) offset. It is subtracted after extraction. The separate tables of expected signed fees at levels seven and eight use a \(2^{95}\) offset. The single-vertex integer table uses 40-bit slots biased by \(2^{39}\).

## Provenance

The definitions in `Spec.lean`, the general cut lemmas in `CutBasic.lean`, the lower-bound proof in `BlowupC5.lean` and the pinned Lake configuration are retained unchanged from our earlier [Erdos23-Cert](https://certxiv.org/abs/certxiv:2612.00127v1) releases (`certXiv:2612.00112v5` and `certXiv:2612.00127v1`, commit `e92ffd9eefad9990bf445badb63621e37318a458`). The original Apache License 2.0 is included. The LF-normalized SHA-256 of the unchanged `Spec.lean` is `0e320fe891d047f43634df194928c5e5bc9884d3682fd5ada63ac0efaa462737`. No proof module for 20 vertices is imported.
