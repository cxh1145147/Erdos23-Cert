import Erdos23.TowerPositive

/-! Coordinates used by a pair test after moving to a canonical seven-tuple.
Slots 0..4 record the original base. Slot 6 records the second new vertex. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4000000
variable {a : Join} {p : Equiv.Perm (Fin 7)}

section
omit [Fintype V]

theorem join_arm (hg : ValidSwaps a.swaps) (hp : ∀ i, (p i).val = a.idx i.val)
    (u : Fin 7 → V) (z : V) :
    let v := shuffleMask a.swaps (arm G (u ∘ p.symm) z)
    v%32 = arm G (backFive u) z ∧ v/64 = (edgeB G (u 0) z).toNat := by
  let v := shuffleMask a.swaps (arm G (u ∘ p.symm) z)
  have hu := shuffle_mask hg (show arm G (u ∘ p.symm) z < 128 from arm_lt G _ _)
  have coord (i : Fin 7) :
      v.testBit (if i.val == 0 then 6 else if i.val == 1 then 5 else i.val-2) =
      edgeB G (u i) z := by
    have he : (if i.val == 0 then 6 else if i.val == 1 then 5 else i.val-2) < 7 := by
      split
      · decide
      split <;> omega
    unfold v
    rw [hu.2 _ he]
    change (arm G (u ∘ p.symm) z).testBit (a.idx i.val) = _
    rw [← hp,arm_at]
    simp
  constructor
  · apply small_ext (b:=5) (Nat.mod_lt _ (by decide)) (arm_lt G _ _)
    intro i
    have hi := coord i.succ.succ
    rw [arm_at]
    change (v % 2^5).testBit i.val = _
    rw [Nat.testBit_mod_two_pow]
    simpa [backFive,i.isLt,Fin.val_succ] using hi
  · have h6 : v.testBit 6 = edgeB G (u 0) z := coord 0
    have eq : v.testBit 6 = decide (v/64%2 = 1) := by
      rw [← Nat.testBit_zero (v/64),show (v/64) = (v >>> 6) by rw [Nat.shiftRight_eq_div_pow]]
      rw [Nat.testBit_shiftRight]
    have hlt : v < 128 := hu.1
    change v/64 = _
    rw [← h6,eq]
    by_cases h : v/64%2 = 1 <;> simp [h] <;> omega

theorem join_value {M : ℕ → List Factor} (hg : ValidSwaps a.swaps)
    (hp : ∀ i, (p i).val = a.idx i.val) (u : Fin 7 → V) (z w : V) :
    ((M a.src).map fun r => pairScore (r.val a.x a.y)
        (r.val (a.y/2) (arm G (prepend (u 0) (backFive u)) z))
        (flag G (backFive u) r z w)).sum =
      a.term M (arm G (u ∘ p.symm) z) (arm G (prepend z (u ∘ p.symm)) w) := by
  obtain ⟨hz,hy⟩ := join_arm G hg hp u z
  obtain ⟨hw,_⟩ := join_arm G hg hp u w
  let t := arm G (prepend z (u ∘ p.symm)) w
  have e : t%2 = (edgeB G z w).toNat := by
    unfold t
    rw [arm_prepend]
    cases edgeB G z w <;> simp
  unfold Join.term pairTotal
  rw [arm_div G (u ∘ p.symm) z w,e]
  have last : (2*shuffleMask a.swaps (arm G (u ∘ p.symm) w)+(edgeB G z w).toNat)%64 =
      arm G (prepend z (backFive u)) w := by
    rw [arm_prepend]
    have bnd : (edgeB G z w).toNat ≤ 1 := by cases edgeB G z w <;> decide
    omega
  rw [last]
  simp only [Factor.coeff,hz,hy,flag,arm_prepend]

end

theorem pair_transfer (M : ℕ → List Factor) (hg : ValidSwaps a.swaps)
    (hp : ∀ i, (p i).val = a.idx i.val) (u : Fin 7 → V) :
    pairRest G (M a.src) a.x a.y u = take2 (rest (u ∘ p.symm))
      (fun z w => a.term M (arm G (u ∘ p.symm) z) (arm G (prepend z (u ∘ p.symm)) w)) := by
  rw [rest_iso]
  unfold pairRest
  congr 1
  funext z w
  exact join_value G hg hp u z w

end Erdos23.N5.Tower
