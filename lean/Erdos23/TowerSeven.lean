import Erdos23.TowerJoinScore
import Erdos23.TowerColor

/-! The total at level seven is the sum of all pair squares. The cut
tests and the one-variable squares can be added at this level. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4500000

theorem allAt_spec {n i : ℕ} {p : ℕ → ℕ → Bool} (h : allAt n p i = true) :
    ∀ j, j < n → p i j = true := fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem base_cost (r : Test7) {g s t : ℕ} (h : r.ok g s = true)
    (hs : eligible 7 g s = true) (e : Bool) :
    r.cost s (2*t+e.toNat) =
    (r.dyes.map fun d => d.score (graph g) s t e).sum +
      (r.singles.map fun a => singleScore (scalar a s) (scalar a t)).sum := by
  have eq : r.start s = (r.dyes.map fun d => d.front (graph g) s).sum := by
    simpa [Test7.ok,hs] using h
  have low : (2*t+e.toNat)%2 = e.toNat := by cases e <;> simp
  have high : (2*t+e.toNat)/2 = t := by
    cases e <;> simp
    omega
  unfold Test7.cost
  rw [eq,low,high]
  simp only [singleScore]
  congr 1
  generalize r.dyes = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    cases e <;> cases ha : a.outside.testBit s <;> cases hb : a.outside.testBit t <;>
      simp [Dye.front,Dye.back,Dye.score,lit,ha,hb] <;> ring

theorem cost_positive (hn : Fintype.card V = 25) (ht : G.CliqueFree 3)
    (hb : ¬ HasCut G 25) (r : Test7) (g : ℕ) (u : Fin 7 → V) (hu : Fits G (graph g) u)
    (h : ∀ s, s < 128 → r.ok g s = true) :
    0 ≤ take2 (rest u) (fun z w => r.cost (arm G u z) (arm G (prepend z u) w)) := by
  have eq (z w : V) := base_cost (t:=arm G u w) r (h _ (arm_lt G u z))
    (eligible_arm G ht hu z) (edgeB G z w)
  simp only [arm_prepend,eq]
  rw [total2_add,two_list,two_list]
  refine add_nonneg (map_nonneg fun d _ => dye_mean G hn hb _ _ hu d)
    (map_nonneg fun a _ => ?_)
  have hs : (rest u).card = 18 := by rw [card_rest u hu.1,hn]
  rw [single_score_sum _ hs (fun z => scalar a (arm G u z))]
  exact mul_nonneg (by decide) (sq_nonneg _)

abbrev Weights := ℕ → ℕ → ℕ → ℤ

noncomputable def level7 (E : ℕ → ℕ) (f : Weights) :=
  ∑ i ∈ range 107, total G (graph (E i)) (fun u : Fin 7 → V =>
    take2 (rest u) fun z w => f i (arm G u z) (arm G (prepend z u) w))

theorem sum_pair_scores (hn : Fintype.card V = 25) (ht : G.CliqueFree 3)
    {D E : ℕ → ℕ} {J : ℕ → List Join} {R : ℕ → ℕ → ℕ}
    (h : (joins D E J R).Sound) (M : ℕ → List Factor) (hm : ∀ i, i < 14 → Safe (M i)) :
    0 ≤ level7 G E (fun j s t => ((J j).map fun a => a.term M s t).sum) := by
  let P (j : ℕ) (a : Join) (u : Fin 7 → V) := take2 (rest u) fun z w =>
    a.term M (arm G u z) (arm G (prepend z u) w)
  have eq := sum_joins G ht h (fun i => pairRest G (M i)) P
    (fun j hj a ha _ hp u _ => pair_transfer G M (join_info h hj ha).2.2.2.1 hp u)
  unfold level7
  simp only [two_list]
  rw [← eq]
  exact sum_nonneg fun i hi =>
    total_pos G _ (fun u hu => pair_positive G hn u hu.1 (hm i (mem_range.mp hi)))

theorem positive7 (hn : Fintype.card V = 25) (ht : G.CliqueFree 3)
    (hb : ¬ HasCut G 25) {D E : ℕ → ℕ} {J : ℕ → List Join} {R : ℕ → ℕ → ℕ}
    (h : (joins D E J R).Sound) (M : ℕ → List Factor) (hm : ∀ i, i < 14 → Safe (M i))
    (row : ℕ → ℕ → ℕ) (hr : ∀ i, i < 107 → Region (RowTest M (E i) (J i) (row i)) 0 128)
    (r : ℕ → Test7) (hk : Region (allAt 128 fun i => (r i).ok (E i)) 0 107) :
    0 ≤ level7 G E (Fees.atSeven ⟨r,fun i => (J i).length,row⟩) := by
  have same (i : ℕ) (hi : i < 107) (u : Fin 7 → V) (hu : Fits G (graph (E i)) u) (z w : V) :
      (digit (row i (arm G u z)) (arm G (prepend z u) w) : ℤ) - ((J i).length:ℤ)*RowBias =
      ((J i).map fun a => a.term M (arm G u z) (arm G (prepend z u) w)).sum := by
    have hrow : bundle M (J i) (arm G u z) = row i (arm G u z) := by
      simpa [RowTest,eligible_arm G ht hu z] using hr i hi _ (Nat.zero_le _) (arm_lt G u z)
    rw [← hrow]
    refine unpack (Route.length_le h (j:=i) hi) ?_ (arm_lt G u z) (arm_lt G _ _)
    intro a ha
    obtain ⟨hsrc,hx,hy,hg,_⟩ := join_info h hi ha
    exact ⟨hm _ hsrc,hx,hy,hg⟩
  unfold level7
  simp only [Fees.atSeven,total2_add,total_add,sum_add_distrib]
  refine add_nonneg ?_ (sum_nonneg fun i hi => total_pos G _ fun u hu =>
    cost_positive G hn ht hb _ _ _ hu (allAt_spec (hk i (Nat.zero_le _) (mem_range.mp hi))))
  refine (sum_pair_scores G hn ht h M hm).trans_eq ?_
  refine sum_congr rfl fun i hi => total_congr G fun u hu => ?_
  simp only [same i (mem_range.mp hi) u hu]

end Erdos23.N5.Tower
