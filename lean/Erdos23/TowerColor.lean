import Erdos23.TowerQuadratic
import Erdos23.TowerRates

/-! Each cut rule colors the seven positions, then all remaining vertices
using just their masks. It supplies a nonnegative mean if all cuts cost
at least 26. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

theorem Dye.realize (d : Dye) (u : Fin 7 → V) (hu : Function.Injective u) :
    ∃ c : V → Bool, (∀ i, c (u i) = d.base.testBit i.val) ∧
      ∀ x ∈ rest u, c x = d.outside.testBit (arm G u x) := by
  let c (x : V) := if h : ∃ i, u i = x then d.base.testBit (Classical.choose h).val
    else d.outside.testBit (arm G u x)
  refine ⟨c,fun i => ?_,fun x hx => ?_⟩
  · have h : ∃ j, u j = u i := ⟨i,rfl⟩
    have eq : Classical.choose h = i := hu (Classical.choose_spec h)
    simp [c,h,eq]
  · have he : ¬∃ i, u i = x := not_exists.mpr ((mem_rest u x).mp hx)
    simp [c,he]

private theorem split_cost (u : Fin 7 → V) (hu : Function.Injective u) (c : V → Bool) :
    inside G univ c = (∑ i, ∑ j, ink G c (u i) (u j)) +
      2*(∑ x ∈ rest u, ∑ i, ink G c (u i) x) + inside G (rest u) c := by
  let B := univ.image u
  have splitV (f : V → ℤ) :
      (∑ x, f x) = (∑ i, f (u i)) + (∑ x ∈ rest u, f x) := by
    simpa only [B,rest,sum_image hu.injOn] using (sum_add_sum_compl B f).symm
  have both : (∑ i, ∑ x ∈ rest u, ink G c (u i) x) =
      ∑ x ∈ rest u, ∑ i, ink G c (u i) x := sum_comm
  have sym : (∑ x ∈ rest u, ∑ i, ink G c x (u i)) =
      ∑ x ∈ rest u, ∑ i, ink G c (u i) x := by
    exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => ink_symm G c x (u i)
  unfold inside
  rw [splitV]
  simp only [splitV (ink G c _),sum_add_distrib,both,sym]
  ring

private theorem seven_sum (f : ℕ → ℤ) :
    (∑ i : Fin 7, f i.val) = ((List.range 7).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  have eq (n : ℕ) : (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
    induction n with
    | zero => simp
    | succ n ih => simp [sum_range_succ,List.range_succ,ih]
  exact eq 7

omit [Fintype V] in
theorem cut_sum (S : Finset V) (hs : S.card = 18)
    (c : V → Bool) (v : ℤ) (B : V → ℤ) :
    take2 S (fun x y => v + 36*B x + 306*ink G c x y) =
      306*(v+2*(∑ x ∈ S, B x)+inside G S c) := by
  have step (x) (hx : x ∈ S) :
      (∑ y ∈ S.erase x, (v + 36*B x + 306*ink G c x y)) =
        17*(v+36*B x)+306*(∑ y ∈ S.erase x, ink G c x y) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_erase_of_mem hx,hs,← mul_sum]
    rfl
  rw [inside_distinct]
  unfold take2 take1
  rw [sum_congr rfl step]
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs]
  norm_num
  ring

theorem dye_mean (hn : Fintype.card V = 25) (hb : ¬ HasCut G 25)
    (g : Pattern) (u : Fin 7 → V) (hu : Fits G g u) (d : Dye) :
    0 ≤ take2 (rest u) (fun x y => d.score g (arm G u x) (arm G u y) (edgeB G x y)) := by
  obtain ⟨c,hc,ho⟩ := d.realize G u hu.1
  have hs : (rest u).card = 18 := by rw [card_rest u hu.1,hn]
  have lo : (52 : ℤ) ≤ inside G univ c := by
    rw [inside_all]
    have := costTwice_lower_bound G hb (univ.filter fun x => c x = true)
    omega
  have center : (∑ i, ∑ j, ink G c (u i) (u j)) = d.center g := by
    rw [Dye.center, ← seven_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← seven_sum]
    simp only [ink,lit,hc,hu.2]
  let B (x : V) := ∑ i, ink G c (u i) x
  have arm_eq (x) (hx : x ∈ rest u) : d.links (arm G u x) = B x := by
    unfold B Dye.links
    rw [← seven_sum]
    simp only [arm_at,ink,lit,hc,ho x hx]
  rw [split_cost G u hu.1 c,center] at lo
  have eq : take2 (rest u) (fun x y => d.score g (arm G u x) (arm G u y) (edgeB G x y)) =
      (d.w : ℤ) * take2 (rest u) (fun x y => d.center g - 52 + 36*B x + 306*ink G c x y) := by
    unfold take2 take1
    simp only [mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [Dye.score,ink,lit,arm_eq x hx,ho x hx,ho y (mem_erase.mp hy).2]
  rw [eq,cut_sum G _ hs]
  apply mul_nonneg (Int.natCast_nonneg _)
  apply mul_nonneg (by decide)
  unfold B
  omega

end Erdos23.N5.Tower
