import Erdos23.TowerSeven
import Erdos23.TowerReach

/-! Move the nonnegative level-seven total to the negative terminal sum.
The checked entries at level eight are equalities of integers. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4500000

omit [Fintype V] in
theorem one_list {A : Type} (S : Finset V) (l : List A) (f : A → V → ℤ) :
    (∑ x ∈ S, (l.map fun a => f a x).sum) = (l.map fun a => ∑ x ∈ S, f a x).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

variable {D E H : ℕ → ℕ} {L K : ℕ → List Link} {R T : ℕ → ℕ → ℕ}

theorem move8 (ht : G.CliqueFree 3) (h : (links 7 107 410 D E L R).Sound)
    (f : Fees) (allow : ℕ → ℕ) (hc : Region (allAt 256 (bound8 f E L allow)) 0 410) :
    level7 G D f.atSeven = ∑ j ∈ range 410, total G (graph (E j)) (fun u : Fin 8 → V =>
      ∑ x ∈ rest u, ceiling8 allow j (arm G u x)) := by
  let F (i s : ℕ) (t : Fin 8 → V) := ∑ w ∈ rest t, f.atSeven i s (arm G t w)
  let P (_j : ℕ) (a : Link) (t : Fin 8 → V) :=
    ∑ w ∈ rest t, f.atSeven a.src a.s (relabel a.idx (arm G t w) 8)
  have eq := sum_links G ht h F P (by
    intro j _ a _ p hp u _
    simp only [F,P,rest_iso,arm_relabel G hp])
  have ex : level7 G D f.atSeven = ∑ j ∈ range 410,
      total G (graph (E j)) (fun t : Fin 8 → V => ((L j).map fun a => P j a t).sum) := by
    rw [← eq]
    simp only [F,level7,take2,take1,rest_prepend]
  rw [ex]
  refine sum_congr rfl fun j hj => total_congr G fun t ht' => ?_
  let cost (a : Link) (w : V) := f.atSeven a.src a.s (relabel a.idx (arm G t w) 8)
  change ((L j).map fun a => ∑ w ∈ rest t, cost a w).sum = _
  rw [← one_list]
  refine sum_congr rfl fun w hw => ?_
  have h0 := allAt_spec (hc j (Nat.zero_le _) (mem_range.mp hj)) _ (arm_lt G t w)
  change f.atEight (L j) (arm G t w) = _
  simpa [bound8,eligible_arm G ht ht' w] using h0

theorem move9 (ht : G.CliqueFree 3) (h : (links 8 410 1897 E H K T).Sound)
    (allow : ℕ → ℕ) :
    (∑ j ∈ range 410, total G (graph (E j)) (fun u : Fin 8 → V =>
      ∑ x ∈ rest u, ceiling8 allow j (arm G u x))) =
    ∑ j ∈ range 1897, total G (graph (H j)) (fun _ : Fin 9 → V => finish9 K allow j) := by
  exact sum_links G ht h (fun i s _ => ceiling8 allow i s) (fun _ a _ => ceiling8 allow a.src a.s)
    (fun _ _ _ _ _ _ _ _ => rfl)

theorem negative7 (ht : G.CliqueFree 3) (h8 : (links 7 107 410 D E L R).Sound)
    (h9 : (links 8 410 1897 E H K T).Sound) (hit : Reached G 9 1897 H)
    (f : Fees) (allow : ℕ → ℕ) (hc : Region (allAt 256 (bound8 f E L allow)) 0 410)
    (hn : Region (negative9 K allow) 0 1897) :
    level7 G D f.atSeven < 0 := by
  rw [move8 G ht h8 f allow hc,move9 G ht h9 allow]
  exact neg_end G hit _ fun j hj => of_decide_eq_true (hn j (Nat.zero_le _) hj)

end Erdos23.N5.Tower
