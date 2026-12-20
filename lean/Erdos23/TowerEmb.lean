import Erdos23.TowerSampling
import Mathlib.Data.Fin.Tuple.Basic

/-! Sums over embeddings of a labelled graph. A new vertex is placed at
position zero. Labels can be permuted after each extension. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

abbrev Pattern := ℕ → ℕ → Bool

def grow (g : Pattern) (s : ℕ) : Pattern
  | 0, 0 => false
  | 0, j+1 => s.testBit j
  | i+1, 0 => s.testBit i
  | i+1, j+1 => g i j

def bits : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | _+1, u => Nat.bit (u 0) (bits fun i => u i.succ)

theorem bits_at (p : Fin b → Bool) (i : Fin b) : (bits p).testBit i.val = p i := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    cases i using Fin.cases with
    | zero => simp only [bits,Fin.val_zero,Nat.testBit_bit_zero]
    | succ i => simp only [bits,Fin.val_succ,Nat.testBit_bit_succ,ih]

theorem bits_lt (p : Fin b → Bool) : bits p < 2^b := by
  induction b with
  | zero => decide +revert
  | succ b ih =>
    have h := ih (fun i => p i.succ)
    have t : (p 0).toNat ≤ 1 := by cases p 0 <;> decide
    rw [bits,Nat.bit_val,pow_succ]
    omega

theorem small_ext {s t : ℕ} (hs : s < 2^b) (ht : t < 2^b)
    (h : ∀ i : Fin b, s.testBit i.val = t.testBit i.val) : s = t := by
  have hm : s % 2^b = t % 2^b := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases hi : i < b
    · simp [hi,h ⟨i,hi⟩]
    · simp [hi]
  rwa [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt ht] at hm

noncomputable def rest (u : Fin b → V) := (univ.image u)ᶜ

theorem mem_rest (u : Fin b → V) (x : V) : x ∈ rest u ↔ ∀ i, u i ≠ x := by
  simp [rest]

theorem card_rest (u : Fin b → V) (h : Function.Injective u) :
    (rest u).card = Fintype.card V - b := by
  rw [rest,card_compl,card_image_of_injective _ h,card_univ,Fintype.card_fin]

def prepend (x : V) (u : Fin b → V) : Fin (b+1) → V := Fin.cons x u

omit [Fintype V] in
theorem prepend_zero (x : V) (u : Fin b → V) : prepend x u 0 = x := Fin.cons_zero _ _
omit [Fintype V] in
theorem prepend_succ (x : V) (u : Fin b → V) (i : Fin b) :
    prepend x u i.succ = u i := Fin.cons_succ _ _ _

theorem rest_prepend (x : V) (u : Fin b → V) : rest (prepend x u) = (rest u).erase x := by
  ext y
  rw [mem_erase,mem_rest,mem_rest]
  constructor
  · intro h
    exact ⟨(show x ≠ y by simpa [prepend_zero] using h 0).symm,
      fun i => by simpa [prepend_succ] using h i.succ⟩
  rintro ⟨hy,h⟩ i
  cases i using Fin.cases
  · simpa [prepend_zero] using hy.symm
  · simpa [prepend_succ] using h _

theorem inj_prepend (x : V) (u : Fin b → V) :
    Function.Injective (prepend x u) ↔ Function.Injective u ∧ x ∈ rest u := by
  rw [mem_rest]
  constructor
  · intro h
    refine ⟨fun i j hij => Fin.succ_injective _ (h ?_),fun i hi => Fin.succ_ne_zero i (h ?_)⟩
    · simpa [prepend_succ] using hij
    · simpa [prepend_zero,prepend_succ] using hi
  rintro ⟨hu,hx⟩ i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact fun _ => rfl
  · intro he
    rw [prepend_zero,prepend_succ] at he
    exact (hx _ he.symm).elim
  · intro he
    rw [prepend_zero,prepend_succ] at he
    exact (hx _ he).elim
  · intro he
    simp only [prepend_succ] at he
    exact congrArg Fin.succ (hu he)

noncomputable def arm (u : Fin b → V) (x : V) : ℕ :=
  bits fun i => edgeB G (u i) x

def Fits (g : Pattern) (u : Fin b → V) : Prop :=
  Function.Injective u ∧ ∀ i j, edgeB G (u i) (u j) = g i.val j.val

omit [Fintype V] in
theorem arm_at (u : Fin b → V) (x : V) (i : Fin b) :
    (arm G u x).testBit i.val = edgeB G (u i) x := bits_at _ _

theorem fits_prepend (u : Fin b → V) (x : V) (g : Pattern) {s : ℕ} (hs : s < 2^b) :
    Fits G (grow g s) (prepend x u) ↔ Fits G g u ∧ x ∈ rest u ∧ arm G u x = s := by
  unfold Fits
  rw [inj_prepend]
  constructor
  · rintro ⟨⟨hi,hx⟩,he⟩
    refine ⟨⟨hi,fun i j => ?_⟩,hx,small_ext (bits_lt _) hs ?_⟩
    · simpa only [prepend_succ,Fin.val_succ,grow] using he i.succ j.succ
    intro i
    rw [arm_at]
    simpa only [prepend_succ,prepend_zero,Fin.val_succ,Fin.val_zero,grow] using he i.succ 0
  rintro ⟨⟨hi,he⟩,hx,rfl⟩
  refine ⟨⟨hi,hx⟩,fun i j => ?_⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [prepend_succ,prepend_zero,Fin.val_succ,Fin.val_zero,grow,arm_at]
  · simp [edgeB]
  · exact edgeB_comm G _ _
  · apply he

noncomputable def total (g : Pattern) (F : (Fin b → V) → ℤ) :=
  ∑ u : Fin b → V, if Fits G g u then F u else 0

theorem total_grow (g : Pattern) {s : ℕ} (hs : s < 2^b) (F : (Fin (b+1) → V) → ℤ) :
    total G (grow g s) F =
      total G g (fun u : Fin b → V => ∑ x ∈ (rest u).filter (fun x => arm G u x = s),
        F (prepend x u)) := by
  unfold total
  rw [← (Fin.consEquiv (fun _ : Fin (b+1) => V)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun u _ => ?_
  change (∑ x : V, if Fits G (grow g s) (prepend x u) then F (prepend x u) else 0) = _
  by_cases hu : Fits G g u
  · simp only [hu, ↓reduceIte]
    have he : (rest u).filter (fun x => arm G u x = s) =
        univ.filter (fun x => Fits G (grow g s) (prepend x u)) := by
      ext x
      simp [fits_prepend G u x g hs,hu]
    rw [he,sum_filter]
  · simp [fits_prepend G u _ g hs,hu]

theorem total_perm (g h : Pattern) (p : Equiv.Perm (Fin b))
    (hp : ∀ i j : Fin b, g i.val j.val = h (p i).val (p j).val)
    (F : (Fin b → V) → ℤ) :
    total G g (fun u => F (u ∘ p.symm)) = total G h F := by
  apply Fintype.sum_equiv (p.arrowCongr (Equiv.refl V))
  intro u
  have he : Fits G g u ↔ Fits G h (u ∘ p.symm) := by
    constructor
    · rintro ⟨hi,ha⟩
      refine ⟨hi.comp p.symm.injective,fun i j => ?_⟩
      simp only [Function.comp_apply,ha,hp,p.apply_symm_apply]
    rintro ⟨hi,ha⟩
    have hu : Function.Injective u := by
      intro i j hij
      exact p.injective (hi (by simpa using hij))
    exact ⟨hu,fun i j => by simpa [← hp] using ha (p i) (p j)⟩
  change (if Fits G g u then F (u ∘ p.symm) else 0) =
    if Fits G h (u ∘ p.symm) then F (u ∘ p.symm) else 0
  simp only [he]

end Erdos23.N5.Tower
