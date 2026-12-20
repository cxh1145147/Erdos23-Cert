import Erdos23.TowerSwap

/-! Carries do not couple the 256 different scores in any checked row. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 30000

theorem digit_mod {n i : ℕ} (hi : i < n) (x : ℕ) :
    digit (x % radix^n) i = digit x i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_test,digit_test,radix,← pow_mul,Nat.testBit_mod_two_pow]
  by_cases hj : j < 96
  · simp [hj,show 96*i+j < 96*n by omega]
  · simp [hj]

theorem digit_sum {α : Type} (l : List α) (w : α → ℕ) {n : ℕ}
    (hc : Clean n (fun i => (l.map fun a => (digit (w a) i : ℤ)).sum))
    {i : ℕ} (hi : i < n) :
    (digit (l.map w).sum i : ℤ) = (l.map fun a => (digit (w a) i : ℤ)).sum := by
  have reduce (k : List α) :
      series n (fun j => (k.map fun a => (digit (w a) j : ℤ)).sum) =
        (↑(k.map fun a => w a % radix^n).sum : ℤ) := by
    induction k with
    | nil => simp [series_zero]
    | cons a k ih =>
      simp only [List.map_cons,List.sum_cons,series_add,series_digit,ih,Nat.cast_add]
  have modsum (k : List α) :
      (k.map w).sum % radix^n = (k.map fun a => w a % radix^n).sum % radix^n := by
    induction k with
    | nil => rfl
    | cons a k ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [Nat.add_mod (w a),ih,← Nat.add_mod,Nat.mod_add_mod]
  have hd := decode hc i hi
  rw [reduce,Int.toNat_natCast] at hd
  rw [← digit_mod hi,modsum,digit_mod hi,hd]

def Join.OK (L : ℕ → List Factor) (a : Join) : Prop :=
  Safe (L a.src) ∧ a.x < 32 ∧ a.y < 64 ∧ ValidSwaps a.swaps

def Join.term (L : ℕ → List Factor) (a : Join) (s t : ℕ) :=
  pairTotal (L a.src) a.x a.y (shuffleMask a.swaps s) ((2*shuffleMask a.swaps (t/2)+t%2)%64)

theorem Join.eval {L : ℕ → List Factor} {a : Join} (h : a.OK L) {s t : ℕ}
    (hs : s < 128) (ht : t < 256) :
    (digit (a.word L s) t : ℤ) = RowBias + a.term L s t ∧
    (digit (a.word L s) t : ℤ) ≤ 29014219670751100192948224 := by
  obtain ⟨ha,hx,hy,hg⟩ := h
  have hv := (shuffle_mask hg hs).1
  have hu := (shuffle_mask hg (x:=t/2) (by omega)).1
  have hw : (2*shuffleMask a.swaps (t/2)+t%2)%64 < 64 := by omega
  have hd := decoded_block ha hx hy hv
  unfold Join.word Join.term
  rw [digit_shuffle hg _ ht,digit_repeat hd.1 (by omega),hd.2 _ hw]
  have bound := (pair_bound ha.2 hx hy hv hw).2
  have len := ha.1
  unfold RowBias
  exact ⟨rfl,by omega⟩

theorem unpack {L : ℕ → List Factor} {J : List Join} (hJ : J.length ≤ 256)
    (ho : ∀ a ∈ J, a.OK L) {s t : ℕ} (hs : s < 128) (ht : t < 256) :
    (digit (bundle L J s) t : ℤ) - (J.length : ℤ)*RowBias =
      (J.map fun a => a.term L s t).sum := by
  have aux (i : ℕ) (hi : i < 256) :
      (J.map fun a => (digit (a.word L s) i : ℤ)).sum =
          (J.length : ℤ)*RowBias + (J.map fun a => a.term L s i).sum ∧
      0 ≤ (J.map fun a => (digit (a.word L s) i : ℤ)).sum ∧
        (J.map fun a => (digit (a.word L s) i : ℤ)).sum ≤
          (J.length : ℤ)*29014219670751100192948224 := by
    clear hJ
    induction J with
    | nil => simp
    | cons a J ih =>
      have prev := ih (fun r hr => ho r (List.mem_cons_of_mem _ hr))
      have now := Join.eval (ho a (List.mem_cons_self ..)) hs hi
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      unfold RowBias at *
      omega
  have clean : Clean 256 (fun i => (J.map fun a => (digit (a.word L s) i : ℤ)).sum) := by
    intro i hi
    dsimp only
    have e := (aux i hi).2
    have hr : radix = 79228162514264337593543950336 := by decide
    omega
  rw [bundle,digit_sum _ _ clean ht,(aux t ht).1]
  omega

end Erdos23.N5.Tower
