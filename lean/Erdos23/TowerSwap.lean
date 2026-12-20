import Erdos23.TowerShift

/-! The left fold on words induces a right fold on the addresses read. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 30000

theorem digit_gate (x : ℕ) {g : Gate} (h : goodGate g = true) {i : ℕ} (hi : i < 256) :
    digit (gateWord g x) i = digit x (2*gateMask g (i/2)+i%2) := by
  let y := (x ^^^ (x >>> (96*delta g))) &&& selectWord g
  have eq : gateWord g x = x ^^^ y ^^^ (y <<< (96*delta g)) := by
    unfold gateWord
    rw [show 192*((1 <<< g.2)-(1 <<< g.1)) = 96*delta g by unfold delta; omega]
    rfl
  have dy (j : ℕ) (hj : j < 256) :
      digit y j = if chosen g j then digit x j ^^^ digit x (j+delta g) else 0 := by
    unfold y
    rw [digit_select _ h hj,digit_xor,digit_shr]
  let dn := decide (delta g ≤ i) && chosen g (i-delta g)
  have low : digit (y <<< (96*delta g)) i =
      if dn then digit x (i-delta g) ^^^ digit x i else 0 := by
    rw [digit_shl]
    by_cases le : delta g ≤ i
    · rw [ite_eq_left le,dy _ (by omega),Nat.sub_add_cancel le]
      simp [dn,le]
    · simp [dn,le]
  rw [eq,digit_xor,digit_xor,low,dy _ hi]
  have act := gate_action h hi
  change (if chosen g i then !dn && (2*gateMask g (i/2)+i%2 == i+delta g)
    else if dn then (2*gateMask g (i/2)+i%2 == i-delta g)
    else (2*gateMask g (i/2)+i%2 == i)) = true at act
  cases up : chosen g i <;> cases down : dn <;> simp [up,down] at act
  · simp [act]
  · simp [act]
    rw [Nat.xor_comm (digit x (i-delta g)),← Nat.xor_assoc]
    simp
  · simp [act,← Nat.xor_assoc]

theorem digit_shuffle {L : List Gate} (ok : ValidSwaps L) (x : ℕ) {i : ℕ}
    (hi : i < 256) :
    digit (shuffleWord L x) i = digit x (2*shuffleMask L (i/2)+i%2) := by
  induction L generalizing x with
  | nil =>
    change digit x i = digit x (2*(i/2)+i%2)
    congr 1
    omega
  | cons g L ih =>
    have t := Bool.and_eq_true_iff.mp (show goodGate g && L.all goodGate from ok)
    have hs := (shuffle_mask t.2 (x := i/2) (by omega)).1
    change digit (shuffleWord L (gateWord g x)) i = _
    rw [ih t.2,digit_gate _ t.1 (by omega)]
    rw [show (2*shuffleMask L (i/2)+i%2)/2 = shuffleMask L (i/2) by omega,
      show (2*shuffleMask L (i/2)+i%2)%2 = i%2 by omega]
    rfl

end Erdos23.N5.Tower
