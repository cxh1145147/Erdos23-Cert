import Erdos23.TowerDigits
import Erdos23.TowerQuadratic

/-! Correctness of the packed integer score at a fixed first pair. -/
namespace Erdos23.N5.Tower
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def Factor.Ok (r : Factor) : Prop := Region (goodFactorAt r) 0 2048

def Safe (L : List Factor) : Prop := L.length ≤ 32 ∧ ∀ r ∈ L, r.Ok

theorem safe_of_tests {L : List Factor} (hlen : L.length ≤ 32)
    (hc : Region (goodFactorsAt L) 0 2048) : Safe L := by
  refine ⟨hlen,fun r hr i hi hu => ?_⟩
  exact List.all_eq_true.mp (hc i hi hu) r hr

theorem Factor.properties {r : Factor} (h : r.Ok) {x y : ℕ} (hx : x < 32) (hy : y < 64) :
    (-1073741824 ≤ r.val x y ∧ r.val x y ≤ 1073741824) ∧
    r.val x y = r.val (y/2) (2*x+y%2) := by
  have t := h (x*64+y) (Nat.zero_le _) (by omega)
  rw [goodFactorAt,show (x*64+y)/64=x by omega,show (x*64+y)%64=y by omega] at t
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  unfold Factor.val UnitBias
  exact ⟨by omega,by rw [t.2]⟩

theorem Factor.symmetric {r : Factor} (h : r.Ok) {x y : ℕ} (hx : x < 32) (hy : y < 32)
    (e : Bool) : r.val x (2*y+e.toNat) = r.val y (2*x+e.toNat) := by
  have hb : e.toNat ≤ 1 := by cases e <;> decide
  have t := (Factor.properties h hx (show 2*y+e.toNat < 64 by omega)).2
  rwa [show (2*y+e.toNat)/2 = y by omega,show (2*y+e.toNat)%2=e.toNat by omega] at t

def Factor.coeff (r : Factor) (x y v w : ℕ) : ℤ :=
  pairScore (r.val x y) (r.val (y/2) (2*(v%32)+v/64)) (r.val (v%32) w)

theorem Factor.repr (r : Factor) (x y v : ℕ) :
    series 64 (r.coeff x y v) = r.expr x y v := by
  unfold Factor.coeff pairScore Factor.expr
  rw [series_mul,series_add,series_const,series_mul]
  congr 2
  rw [show series 64 (fun i => r.val (v%32) i) =
      ((r.row (v%32) % (1 <<< 6144) : ℕ) : ℤ) - UnitBias * (stripe 64 : ℤ) by
        unfold Factor.val
        rw [series_sub,expanded,series_const]]
  norm_num

theorem Factor.bound {r : Factor} (hr : r.Ok) {x y v w : ℕ}
    (hx : x < 32) (hy : y < 64) (hv : v < 128) (hw : w < 64) :
    -302231454903657293676544 ≤ r.coeff x y v w ∧
      r.coeff x y v w ≤ 302231454903657293676544 := by
  have h1 := (Factor.properties hr hx hy).1
  have h2 := (Factor.properties hr (show y/2 < 32 by omega)
    (show 2*(v%32)+v/64 < 64 by omega)).1
  have h3 := (Factor.properties hr (show v%32 < 32 by omega) hw).1
  have bound (a b c : ℤ) (ha : -1073741824 ≤ a ∧ a ≤ 1073741824)
      (hb : -1073741824 ≤ b ∧ b ≤ 1073741824)
      (hc : -1073741824 ≤ c ∧ c ≤ 1073741824) :
      -302231454903657293676544 ≤ pairScore a b c ∧
      pairScore a b c ≤ 302231454903657293676544 := by
    apply abs_le.mp
    unfold pairScore
    rw [abs_mul]
    have hu : |380*a| ≤ 408021893120 := abs_le.mpr (by omega)
    have ht : |2*a+72*b+306*c| ≤ 408021893120 := abs_le.mpr (by omega)
    exact (mul_le_mul hu ht (abs_nonneg _) (by decide)).trans (by decide)
  exact bound _ _ _ h1 h2 h3

def pairTotal (L : List Factor) (x y v w : ℕ) :=
  (L.map fun r => r.coeff x y v w).sum

theorem pair_bound {L : List Factor} (hl : ∀ r ∈ L, r.Ok) {x y v w : ℕ}
    (hx : x < 32) (hy : y < 64) (hv : v < 128) (hw : w < 64) :
    -(L.length:ℤ)*302231454903657293676544 ≤ pairTotal L x y v w ∧
    pairTotal L x y v w ≤ (L.length:ℤ)*302231454903657293676544 := by
  unfold pairTotal
  induction L with
  | nil => simp
  | cons r L ih =>
    have hh := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    have hr := Factor.bound (hl r (List.mem_cons_self ..)) hx hy hv hw
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem series_lt {n : ℕ} {f : ℕ → ℤ} (h : Clean n f) : (series n f).toNat < radix^n := by
  induction n generalizing f with
  | zero => simp [series]
  | succ n ih =>
    let g (j : ℕ) := f (j+1)
    have hg : Clean n g := fun j hj => h _ (by omega)
    have a := h 0 (by omega)
    have tail := series_nonneg hg
    have hlt := ih hg
    have le := Nat.mul_le_mul_left radix hlt
    rw [series,Int.toNat_add a.1 (Int.mul_nonneg (Int.natCast_nonneg _) tail),
      Int.toNat_mul (Int.natCast_nonneg _) tail,Int.toNat_natCast,pow_succ']
    rw [Nat.mul_succ] at le
    change (f 0).toNat + radix*(series n g).toNat < _
    omega

theorem decoded_block {L : List Factor} (hl : Safe L) {x y v : ℕ}
    (hx : x < 32) (hy : y < 64) (hv : v < 128) :
    block L x y v < 2^6144 ∧
    ∀ w, w < 64 → (digit (block L x y v) w : ℤ) = RowBias + pairTotal L x y v w := by
  let f (j : ℕ) := RowBias + pairTotal L x y v j
  have clean : Clean 64 f := by
    intro i hi
    have h := pair_bound hl.2 hx hy hv hi
    have hn := hl.1
    have hr : radix = 79228162514264337593543950336 := by decide
    dsimp only [f,RowBias]
    omega
  have eq : block L x y v = (series 64 f).toNat := by
    unfold f pairTotal block
    rw [series_add,series_const,series_list 64 L (fun r => r.coeff x y v)]
    simp only [Factor.repr]
  rw [eq]
  rw [show (2:ℕ)^6144 = radix^64 by decide +kernel]
  exact ⟨series_lt clean, fun w hw => decode clean w hw⟩

end Erdos23.N5.Tower
