import Erdos23.TowerGate
import Erdos23.TowerBlock

/-! Transposing two base positions permutes whole digits. These identities
hold for arbitrary words in the specified slots. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 30000

theorem digit_test (x i j : ℕ) :
    (digit x i).testBit j = (decide (j < 96) && x.testBit (96*i+j)) := by
  unfold digit
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem digit_xor (x y i : ℕ) :
    digit (x ^^^ y) i = (digit x i ^^^ digit y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_test,Nat.testBit_xor]
  by_cases h : j < 96 <;> simp [h]

theorem digit_or (x y i : ℕ) :
    digit (x ||| y) i = (digit x i ||| digit y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_test,Nat.testBit_or]
  by_cases h : j < 96 <;> simp [h]

theorem digit_shr (x d i : ℕ) :
    digit (x >>> (96*d)) i = digit x (i+d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_test,digit_test,Nat.testBit_shiftRight]
  rw [show 96*d+(96*i+j)=96*(i+d)+j by omega]

theorem digit_shl (x d i : ℕ) :
    digit (x <<< (96*d)) i = if d ≤ i then digit x (i-d) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_test,Nat.testBit_shiftLeft]
  by_cases h : d ≤ i
  · rw [ite_eq_left h,digit_test,show 96*i+j-96*d = 96*(i-d)+j by omega]
    simp [show 96*i+j ≥ 96*d by omega]
  rw [ite_eq_right h]
  by_cases hj : j < 96
  · simp [show ¬96*i+j ≥ 96*d by omega]
  · simp [hj]

theorem digit_high {x n : ℕ} (h : x < 2^(96*n)) {i : ℕ} (hi : n ≤ i) :
    digit x i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hle : 2^(96*n) ≤ (2:ℕ)^(96*i+j) := Nat.pow_le_pow_right (by decide) (by omega)
  simp [digit_test,Nat.testBit_lt_two_pow (h.trans_le hle)]

theorem digit_repeat {x : ℕ} (h : x < 2^6144) {i : ℕ} (hi : i < 256) :
    digit (repeatFour x) i = digit x (i%64) := by
  have hh (k : ℕ) (hk : 64 ≤ k) : digit x k = 0 := digit_high (n:=64) h hk
  unfold repeatFour
  change digit ((x ||| (x <<< (96*64))) ||| ((x ||| (x <<< (96*64))) <<< (96*128))) i = _
  rw [digit_or,digit_shl,digit_or,digit_shl]
  by_cases h1 : 128 ≤ i
  · rw [ite_eq_left h1,ite_eq_left (by omega),hh i (by omega),hh (i-64) (by omega),digit_or,digit_shl]
    by_cases h2 : 64 ≤ i-128
    · rw [ite_eq_left h2,hh (i-128) h2,show i%64=i-128-64 by omega]
      simp
    · rw [ite_eq_right h2,show i%64=i-128 by omega]
      simp
  rw [ite_eq_right h1]
  by_cases h2 : 64 ≤ i
  · rw [ite_eq_left h2,hh i h2,show i%64=i-64 by omega]
    simp
  · rw [ite_eq_right h2,Nat.mod_eq_of_lt (by omega)]
    simp

theorem selector_bit {a i j : ℕ} (ha : a < 7) (hi : i < 256) (hj : j < 96) :
    (selector a).testBit (96*i+j) = (i/2).testBit a := by
  have eq : digit (selector a) i = if (i/2).testBit a then 2^96-1 else 0 :=
    gates_select ⟨a,ha⟩ ⟨i,hi⟩
  rw [← digit_bit _ _ _ hj,eq]
  split
  · rw [Nat.testBit_two_pow_sub_one]
    simp_all only [decide_eq_true_eq]
  · simp_all

def selectWord (g : Gate) : ℕ := selector g.1 &&& (((1 <<< 24576)-1) ^^^ selector g.2)

theorem digit_select (x : ℕ) {g : Gate} (h : goodGate g = true) {i : ℕ} (hi : i < 256) :
    digit (x &&& selectWord g) i = if chosen g i then digit x i else 0 := by
  obtain ⟨ha,hb⟩ := gate_range h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 96
  · rw [digit_bit _ _ _ hj,selectWord,Nat.testBit_and,Nat.testBit_and,
      Nat.testBit_xor,selector_bit (ha.trans hb) hi hj,selector_bit hb hi hj,
      Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    have hlt : 96*i+j < 24576 := by omega
    cases hx : (i/2).testBit g.1 <;> cases hy : (i/2).testBit g.2 <;>
      simp [chosen,hx,hy,hlt,digit_bit _ _ _ hj]
  split <;> simp [digit_test,hj]

end Erdos23.N5.Tower
