import Erdos23.FlipArithmetic

/-!
# Erdos23 — `FlipArithmeticN4`

Pure natural-number arithmetic lemmas for the `n = 4` degree-branch case
analysis. All bounded-variable lemmas are verified on small finite grids with
`decide` after case-splitting with `omega`, while `choose2_add_one_ge` is proved
algebraically for all `s : ℕ`.
-/

namespace Erdos23

/-- The two-step flip term `(d - r) * (2r + 2 - d)` with truncated
natural-number subtraction. -/
def twoStepTerm (r d : ℕ) : ℕ :=
  (d - r) * (2 * r + 2 - d)

/-- `D ≤ 4` bound. -/
theorem flip_n4_le_four (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 4) :
    15 * r ≤ 2 * flipTerm r d + 33 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D = 5` degree-dependent bound. -/
theorem flip_n4_five_deg (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    9 * r ≤ flipTerm r d + 3 * d + 9 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> (first | decide | omega)

/-- `D = 5` constant bound. -/
theorem flip_n4_five_const (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    9 * r ≤ flipTerm r d + 24 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D = 6` bound. -/
theorem flip_n4_six (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 6) :
    8 * r ≤ flipTerm r d + 3 * d + 6 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | decide | omega)

/-- `D = 9` main bound. -/
theorem flip_n4_nine (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 9) (hr5 : r ≤ 5) :
    5 * r ≤ flipTerm r d + 16 + (if 8 ≤ d then 4 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D ≤ 7` low-degree bound for `r ≤ 5`. -/
theorem flip_n4_nine_low (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 7) (hr5 : r ≤ 5) :
    4 * r + (if r = 5 then 7 else 0) ≤ flipTerm r d + 12 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D ≤ 9`, `r = 5`: nonvanishing lower bound. -/
theorem flip_n4_nine_high_five (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 9) (hr5 : r = 5) :
    5 ≤ flipTerm r d := by
  rw [hr5]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- `D ≤ 8`, `r = 5`: sharpened lower bound at the boundary. -/
theorem flip_n4_nine_eight_five (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 8) (hr5 : r = 5) :
    10 ≤ flipTerm r d := by
  rw [hr5]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D ≤ 7`, `r = 4`: nonvanishing lower bound. -/
theorem flip_n4_nine_low_four (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 7) (hr4 : r = 4) :
    4 ≤ flipTerm r d := by
  rw [hr4]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `D ≤ 6`, `r = 4`: sharpened lower bound. -/
theorem flip_n4_nine_six_four (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 6) (hr4 : r = 4) :
    8 ≤ flipTerm r d := by
  rw [hr4]
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Combined `(f, g)` linear certificate (Lemma 2.1), first inequality, for
`D ≤ 8`. -/
theorem joint_fg_bound1 (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 8) :
    11 * r ≤ flipTerm r d + 4 * d + 12 + (if 8 ≤ d then 1 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (first | decide | omega)

/-- Combined `(f, g)` linear certificate (Lemma 2.1), second inequality, for
`D ≤ 8`. -/
theorem joint_fg_bound2 (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 8) :
    31 * r ≤ 4 * flipTerm r d + 3 * twoStepTerm r d + 6 * d + 39 +
      (if 8 ≤ d then 13 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
      r = 8 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Small-integer deficit bound for `1 ≤ t ≤ 7`. -/
theorem opt_root_deficit_bound (t : ℕ) (ht1 : 1 ≤ t) (ht7 : t ≤ 7) :
    t * (7 - t) ≤ 6 * t - 2 * (t - 1) := by
  have ht' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The inequality `2s ≤ 2 + s(s-1)` for all `s`. -/
theorem choose2_add_one_ge (s : ℕ) : 2 * s ≤ 2 + s * (s - 1) := by
  by_cases hs : s ≤ 2
  · have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hs' with rfl | rfl | rfl <;> decide
  · have hmul : s * 2 ≤ s * (s - 1) := Nat.mul_le_mul_left s (by omega)
    omega

/-- Uniform version of `opt_root_deficit_bound`, valid for all `0 ≤ t ≤ 7`. -/
theorem deficit_sq_seven (t : ℕ) (ht : t ≤ 7) :
    t * (7 - t) + 2 * (t - 1) ≤ 6 * t := by
  have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Erdos23
