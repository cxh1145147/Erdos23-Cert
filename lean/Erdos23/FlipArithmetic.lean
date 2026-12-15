module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Erase
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.Push

/-!
# Erdos23 — `FlipArithmetic`

Pure natural-number arithmetic lemmas used by the degree-branch case analysis
in `CaseN3.lean`. This module is completely independent of graph theory.
-/

@[expose] public section

namespace Erdos23

/-- The flip term `r * (2r - d)` with truncated natural-number subtraction. -/
def flipTerm (r d : ℕ) : ℕ :=
  r * (2 * r - d)

theorem flip_le_four (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 4) :
    6 * r ≤ flipTerm r d + 2 * d + 4 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl <;> decide

theorem flip_le_five (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    3 * r ≤ flipTerm r d + 6 := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem flip_le_five_indep (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 5) :
    6 * r ≤ flipTerm r d + 12 + (if 5 ≤ d then 3 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem flip_le_six_sharp (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 6) :
    4 * r + (r - 3) + (3 - r) ≤ flipTerm r d + 9 + (if 6 ≤ d then 3 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem flip_le_seven (r d : ℕ) (hr : r ≤ d) (hd : d ≤ 7) :
    4 * r ≤ flipTerm r d + 9 + (if 6 ≤ d then 3 else 0) := by
  have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- For the `D = 6` branch: if a finite set `R` of size `8` satisfies
`∑ r x = 20 + 2k` and the total deviation `∑ ((r x - 3) + (3 - r x)) ≤ 1`,
then `k = 2` and every `r x` equals `3`. -/
theorem all_eq_three_of_sum_dev_le_one {α : Type*} (R : Finset α) (r : α → ℕ) (k : ℕ)
    (hcard : R.card = 8)
    (hsum : ∑ x ∈ R, r x = 20 + 2 * k)
    (hdev : ∑ x ∈ R, ((r x - 3) + (3 - r x)) ≤ 1) :
    k = 2 ∧ ∀ x ∈ R, r x = 3 := by
  classical
  have ht_nonneg : ∀ x ∈ R, 0 ≤ (r x - 3) + (3 - r x) := by
    intro x _
    omega
  have ht_le : ∀ x ∈ R, (r x - 3) + (3 - r x) ≤ 1 := by
    intro x hx
    calc (r x - 3) + (3 - r x)
        ≤ ∑ y ∈ R, ((r y - 3) + (3 - r y)) :=
          Finset.single_le_sum ht_nonneg hx
      _ ≤ 1 := hdev
  have hr_cases : ∀ x ∈ R, r x = 2 ∨ r x = 3 ∨ r x = 4 := by
    intro x hx
    have := ht_le x hx
    omega
  have ht_val : ∀ x ∈ R, ((r x - 3) + (3 - r x)) = if r x = 3 then 0 else 1 := by
    intro x hx
    rcases hr_cases x hx with h | h | h <;> simp [h]
  have all_three : ∀ x ∈ R, r x = 3 := by
    by_contra h
    push Not at h
    obtain ⟨x0, hx0, hne⟩ := h
    have htx0 : (r x0 - 3) + (3 - r x0) = 1 := by
      rw [ht_val x0 hx0]
      simp [hne]
    have herase_zero : ∑ z ∈ R.erase x0, ((r z - 3) + (3 - r z)) = 0 := by
      have hnonneg_erase : ∀ z ∈ R.erase x0, 0 ≤ (r z - 3) + (3 - r z) := by
        intro z hz
        exact ht_nonneg z (Finset.mem_of_mem_erase hz)
      have hsplit :
          ((r x0 - 3) + (3 - r x0)) +
              ∑ z ∈ R.erase x0, ((r z - 3) + (3 - r z)) =
            ∑ z ∈ R, ((r z - 3) + (3 - r z)) :=
        Finset.add_sum_erase R (fun z => (r z - 3) + (3 - r z)) hx0
      have hle : ∑ z ∈ R.erase x0, ((r z - 3) + (3 - r z)) ≤ 0 := by
        omega
      exact Nat.le_antisymm hle (Finset.sum_nonneg hnonneg_erase)
    have hother : ∀ y ∈ R.erase x0, r y = 3 := by
      intro y hy
      have hyR : y ∈ R := Finset.mem_of_mem_erase hy
      have hty : (r y - 3) + (3 - r y) = 0 := by
        have hnonneg_erase : ∀ z ∈ R.erase x0, 0 ≤ (r z - 3) + (3 - r z) := by
          intro z hz
          exact ht_nonneg z (Finset.mem_of_mem_erase hz)
        have hle : (r y - 3) + (3 - r y) ≤
            ∑ z ∈ R.erase x0, ((r z - 3) + (3 - r z)) :=
          Finset.single_le_sum hnonneg_erase hy
        omega
      by_cases h3 : r y = 3
      · exact h3
      · rw [ht_val y hyR, ite_eq_right_iff.mpr (fun h => absurd h h3)] at hty
        omega
    have hsum_erase_r : r x0 + 21 = 20 + 2 * k := by
      have h21 : ∑ y ∈ R.erase x0, r y = 21 := by
        calc ∑ y ∈ R.erase x0, r y
            = ∑ y ∈ R.erase x0, 3 :=
              Finset.sum_congr rfl (fun y hy => hother y hy)
          _ = (R.erase x0).card • 3 := Finset.sum_const 3
          _ = 21 := by
              rw [Finset.card_erase_of_mem hx0, hcard]
              decide
      have hsplit : r x0 + ∑ y ∈ R.erase x0, r y = ∑ y ∈ R, r y :=
        Finset.add_sum_erase R r hx0
      rw [h21, hsum] at hsplit
      exact hsplit
    rcases hr_cases x0 hx0 with h | h | h
    · rw [h] at hsum_erase_r; omega
    · exact hne h
    · rw [h] at hsum_erase_r; omega
  have hsum24 : ∑ x ∈ R, r x = 24 := by
    calc ∑ x ∈ R, r x = ∑ x ∈ R, 3 := Finset.sum_congr rfl all_three
      _ = R.card • 3 := Finset.sum_const 3
      _ = 24 := by rw [hcard]; decide
  exact ⟨by omega, all_three⟩

end Erdos23
