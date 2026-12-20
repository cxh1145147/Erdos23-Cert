import Erdos23.TowerCheck

/-! A transposition acts on seven positions. Adding a low bit for the
adjacency of the last two vertices gives its action on 256 slots. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 1000000000
set_option maxRecDepth 12000
set_option Elab.async false

def goodGate (g : Gate) : Bool := (g.1 < g.2) && (g.2 < 7)
def ValidSwaps (l : List Gate) : Prop := l.all goodGate = true

def delta (g : Gate) : Nat := 2*((1 <<< g.2)-(1 <<< g.1))
def chosen (g : Gate) (i : Nat) : Bool :=
  (i/2).testBit g.1 && !(i/2).testBit g.2

def bitAction (g : Gate) (x : Nat) : Bool :=
  let y := gateMask g x
  (y < 128) && (List.range 7).all (fun i =>
    (y.testBit i == x.testBit (gateIndex g i)))

def wordAction (g : Gate) (i : Nat) : Bool :=
  let h := delta g
  let j := 2*gateMask g (i/2)+i%2
  let up := chosen g i
  let down := (h ≤ i) && chosen g (i-h)
  if up then !down && (j == i+h)
  else if down then (j == i-h)
  else (j == i)

theorem gates_bit : ∀ a b : Fin 7,
    goodGate (a.val,b.val) = true →
    ∀ x : Fin 128, bitAction (a.val,b.val) x.val = true := by decide +kernel

theorem gates_word : ∀ a b : Fin 7,
    goodGate (a.val,b.val) = true →
    ∀ i : Fin 256, wordAction (a.val,b.val) i.val = true := by decide +kernel

theorem gates_select : ∀ a : Fin 7, ∀ j : Fin 256,
    digit (selector a.val) j.val =
      if (j.val/2).testBit a.val then 2^96-1 else 0 := by decide +kernel

theorem gate_range {g : Gate} (h : goodGate g = true) : g.1 < g.2 ∧ g.2 < 7 := by
  simpa [goodGate] using h

theorem gate_bound {g : Gate} (h : goodGate g = true) {i : Nat} (hi : i < 7) :
    gateIndex g i < 7 := by
  have := gate_range h
  unfold gateIndex
  split
  · omega
  split <;> omega

theorem gate_inverse (g : Gate) (i : Nat) : gateIndex g (gateIndex g i) = i := by
  unfold gateIndex
  split <;> simp_all

theorem gate_bit_info {g : Gate} (h : goodGate g = true) {x : Nat} (hx : x < 128) :
    gateMask g x < 128 ∧ ∀ i, i < 7 → (gateMask g x).testBit i =
      x.testBit (gateIndex g i) := by
  have hg := gate_range h
  have q : bitAction g x = true :=
    gates_bit ⟨g.1,by omega⟩ ⟨g.2,hg.2⟩ h ⟨x,hx⟩
  simpa [bitAction,List.all_eq_true] using q

theorem gate_action {g : Gate} (h : goodGate g = true) {i : Nat} (hi : i < 256) :
    wordAction g i = true := by
  have hg := gate_range h
  exact gates_word ⟨g.1,by omega⟩ ⟨g.2,hg.2⟩ h ⟨i,hi⟩

theorem shuffle_bound {l : List Gate} (ok : ValidSwaps l) {i : Nat} (hi : i < 7) :
    shuffleIndex l i < 7 := by
  induction l generalizing i with
  | nil => exact hi
  | cons g l ih =>
    have t := Bool.and_eq_true_iff.mp (show goodGate g && l.all goodGate from ok)
    exact ih t.2 (gate_bound t.1 hi)

theorem shuffle_mask {l : List Gate} (ok : ValidSwaps l) {x : Nat} (hx : x < 128) :
    shuffleMask l x < 128 ∧ ∀ i, i < 7 →
      (shuffleMask l x).testBit i = x.testBit (shuffleIndex l i) := by
  induction l with
  | nil => exact ⟨hx,fun i _ => rfl⟩
  | cons g l ih =>
    have t := Bool.and_eq_true_iff.mp (show goodGate g && l.all goodGate from ok)
    have ht := ih t.2
    have hi := gate_bit_info t.1 ht.1
    refine ⟨hi.1, fun i h => ?_⟩
    exact (hi.2 i h).trans (ht.2 _ (gate_bound t.1 h))

end Erdos23.N5.Tower
