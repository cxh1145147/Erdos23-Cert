import Erdos23.TowerIndexing

/-! The neighborhood of every extra vertex is independent on the prefix.
Checked isomorphisms act by genuine permutations. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}


theorem grow_eq (g : Pattern) (s : ℕ) : grow g s = adjoin g s := by
  funext i j
  cases i <;> cases j <;> rfl

theorem iso_valid {f : ℕ → ℕ} {g h : Pattern} (v : isoCheck b f g h = true) :
    ∃ p : Equiv.Perm (Fin b), (∀ i, (p i).val = f i.val) ∧
      ∀ i j, g i.val j.val = h (p i).val (p j).val := by
  simp only [isoCheck,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at v
  let u (i : Fin b) : Fin b := ⟨f i.val,(v _ i.isLt).1⟩
  have inj : Function.Injective u := by
    intro x y e
    exact Fin.ext (((v _ x.isLt).2 _ y.isLt).1.resolve_left (not_not.mpr (congrArg Fin.val e)))
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj),fun i => rfl,
    fun i j => ((v _ i.isLt).2 _ j.isLt).2⟩

theorem rest_iso (u : Fin b → V) (p : Equiv.Perm (Fin b)) :
    rest (u ∘ p.symm) = rest u := by
  ext x
  rw [mem_rest,mem_rest]
  exact ⟨fun h i => by simpa using h (p i),fun h i => h _⟩

section
omit [Fintype V]

theorem fits_iso {u : Fin b → V} {g h : Pattern} (hu : Fits G g u)
    (p : Equiv.Perm (Fin b)) (hp : ∀ i j, g i.val j.val = h (p i).val (p j).val) :
    Fits G h (u ∘ p.symm) :=
  ⟨hu.1.comp p.symm.injective,fun i j => by
    simp only [Function.comp_apply,hu.2,hp,p.apply_symm_apply]⟩

theorem arm_lt (u : Fin b → V) (x : V) : arm G u x < 2^b := bits_lt _

theorem arm_prepend (u : Fin b → V) (x y : V) :
    arm G (prepend x u) y = 2*arm G u y + (edgeB G x y).toNat := by
  unfold arm
  rw [bits,Nat.bit_val]
  simp only [prepend_zero,prepend_succ]

theorem relabel_eq (p : ℕ → ℕ) (s : ℕ) (u : Fin b → Bool)
    (h : ∀ i : Fin b, s.testBit (p i.val) = u i) : relabel p s b = bits u := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [relabel,bits,Nat.bit_val,ih (fun i => p (i+1)) (fun i => u i.succ)
      (fun i => h i.succ),add_comm]
    rw [show s.testBit (p 0) = u 0 from h 0]

theorem arm_relabel {f : ℕ → ℕ} {p : Equiv.Perm (Fin b)} (hp : ∀ i, (p i).val = f i.val)
    (u : Fin b → V) (x : V) :
    relabel f (arm G (u ∘ p.symm) x) b = arm G u x := by
  apply relabel_eq
  intro i
  rw [← hp,arm_at]
  simp

end

private theorem no_tri (ht : G.CliqueFree 3) {a b c : V} (ha : edgeB G a c = true)
    (hb : edgeB G b c = true) (hab : edgeB G a b = true) : False := by
  simp only [edgeB,decide_eq_true_eq] at *
  exact indep_neighborFinset G ht c ((G.mem_neighborFinset c a).mpr ha.symm)
    ((G.mem_neighborFinset c b).mpr hb.symm) hab.ne hab

theorem disjoint_bits {x y : ℕ} (hs : y < 2^b)
    (h : ∀ i : Fin b, x.testBit i.val = true → y.testBit i.val = true → False) :
    x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < b
  · have k : ¬(x.testBit i = true ∧ y.testBit i = true) :=
      fun e => h ⟨i,hi⟩ e.1 e.2
    simpa using k
  · have he := Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))
    simp [he]

theorem eligible_arm (ht : G.CliqueFree 3) {g : ℕ} {u : Fin b → V}
    (hu : Fits G (graph g) u) (x : V) : eligible b g (arm G u x) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (arm_lt G u x),List.all_eq_true.mpr ?_⟩
  intro i hi
  let a : Fin b := ⟨i,List.mem_range.mp hi⟩
  by_cases h : (arm G u x).testBit i = true
  · have ha : edgeB G (u a) x = true := (arm_at G u x a).symm.trans h
    have e : line g i &&& arm G u x = 0 := by
      apply disjoint_bits (arm_lt G u x)
      intro j h1 h2
      exact no_tri G ht ha ((arm_at G u x j).symm.trans h2) ((hu.2 a j).trans h1)
    simp [e]
  · simp [h]

theorem pair_arm (ht : G.CliqueFree 3) {g : ℕ} {u : Fin 5 → V}
    (hu : Fits G (graph g) u) (x y : V) :
    pairEligible g (arm G u x) (arm G (prepend x u) y) = true := by
  rw [pairEligible,arm_prepend]
  have hx := eligible_arm G ht hu x
  have hy := eligible_arm G ht hu y
  cases h : edgeB G x y
  · simp [hx,hy]
  · have e : arm G u x &&& arm G u y = 0 := by
      apply disjoint_bits (arm_lt G u y)
      intro i h1 h2
      exact no_tri G ht ((arm_at G u y i).symm.trans h2) h ((arm_at G u x i).symm.trans h1)
    simp [hx,hy,e,show (2*arm G u y+1)/2=arm G u y by omega]

end Erdos23.N5.Tower
