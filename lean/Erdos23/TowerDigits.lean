import Erdos23.TowerCheck
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Basic

/-! A signed polynomial identity in base 2^96. All packed equalities used
below are justified by explicit coefficient bounds. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def radix : ℕ := 2^96

def series : ℕ → (ℕ → ℤ) → ℤ
 | 0, _ => 0
 | n+1, f => f 0 + (radix : ℤ)*series n (fun i => f (i+1))

theorem series_add (n : ℕ) (f g : ℕ → ℤ) :
    series n (fun i => f i+g i) = series n f + series n g := by
  induction n generalizing f g with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

theorem series_mul (n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    series n (fun i => a*f i) = a * series n f := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    simp only [series,ih (fun i => f (i+1))]
    ring

theorem series_zero (n : ℕ) : series n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [series,ih]

theorem series_sub (n : ℕ) (f g : ℕ → ℤ) :
    series n (fun i => f i-g i) = series n f - series n g := by
  have h := series_add n f (fun i => -1*g i)
  rw [series_mul] at h
  simpa only [neg_mul,one_mul,sub_eq_add_neg] using h

theorem series_list {α : Type} (n : ℕ) (l : List α) (f : α → ℕ → ℤ) :
    series n (fun i => (l.map fun x => f x i).sum) =
      (l.map fun x => series n (f x)).sum := by
  induction l with
  | nil => simp [series_zero]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,series_add,ih]

theorem stripe64 : series 64 (fun _ => 1) = (stripe 64 : ℤ) := by decide +kernel

theorem series_const (a : ℤ) : series 64 (fun _ => a) = a * (stripe 64 : ℤ) := by
  simpa only [stripe64,mul_one] using series_mul 64 a (fun _ => 1)

theorem digit_eq (x i : ℕ) : digit x i = (x / radix^i) % radix := by
  simp only [digit,radix,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]

theorem digit_zero (x : ℕ) : digit x 0 = x%radix := by
  rw [digit_eq,pow_zero,Nat.div_one]

theorem digit_step (x i : ℕ) : digit x (i+1) = digit (x/radix) i := by
  rw [digit_eq,digit_eq,pow_succ',Nat.div_div_eq_div_mul]

theorem series_digit (n x : ℕ) :
    series n (fun i => (digit x i : ℤ)) = (↑(x % radix^n) : ℤ) := by
  induction n generalizing x with
  | zero => simp [series]
  | succ n ih =>
    rw [series,pow_succ',Nat.mod_mul,digit_zero]
    simp only [digit_step,ih,Nat.cast_add,Nat.cast_mul]

theorem expanded (x : ℕ) :
    series 64 (fun i => (digit x i : ℤ)) = (↑(x % (1 <<< 6144)) : ℤ) := by
  rw [series_digit]
  rfl

def Clean (n : ℕ) (f : ℕ → ℤ) := ∀ i, i < n → 0 ≤ f i ∧ f i < (radix:ℤ)

theorem series_nonneg {n : ℕ} {f : ℕ → ℤ} (h : Clean n f) : 0 ≤ series n f := by
  induction n generalizing f with
  | zero => exact le_refl _
  | succ n ih =>
    rw [series]
    exact add_nonneg (h 0 (by omega)).1 (Int.mul_nonneg (Int.natCast_nonneg _)
      (ih (f := fun i => f (i+1)) fun i hi => h _ (by omega)))

theorem decode {n : ℕ} {f : ℕ → ℤ} (h : Clean n f) (i : ℕ) (hi : i < n) :
    (digit (series n f).toNat i : ℤ) = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    let g (j : ℕ) := f (j+1)
    have hg : Clean n g := fun j hj => h _ (by omega)
    have a := h 0 (by omega)
    have head : (f 0).toNat < radix := by omega
    have tail := series_nonneg hg
    have he : (series (n+1) f).toNat = (f 0).toNat + radix*(series n g).toNat := by
      rw [series,Int.toNat_add a.1 (Int.mul_nonneg (Int.natCast_nonneg _) tail),
        Int.toNat_mul (Int.natCast_nonneg _) tail,Int.toNat_natCast]
    rw [he]
    cases i with
    | zero =>
      rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt head,Int.toNat_of_nonneg a.1]
    | succ i =>
      rw [digit_step,Nat.add_mul_div_left _ _ (show 0 < radix by decide),
        Nat.div_eq_of_lt head,zero_add]
      exact ih hg i (by omega)

theorem digit_bit (x i j : ℕ) (hj : j < 96) :
    (digit x i).testBit j = x.testBit (96*i+j) := by
  unfold digit
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp [hj]

theorem less_radix (x i : ℕ) : digit x i < 2^96 := by
  rw [digit_eq]
  exact Nat.mod_lt _ (by decide)

end Erdos23.N5.Tower
