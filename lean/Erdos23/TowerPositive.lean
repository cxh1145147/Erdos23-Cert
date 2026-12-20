import Erdos23.TowerTransfer
import Erdos23.TowerUnpack

/-! Interpret the four ordered exterior vertices of a pair square as two
successive samples of size two. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4500000

theorem map_nonneg {A : Type} {l : List A} {f : A → ℤ}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

section
omit [Fintype V]

theorem two_list {A : Type} (S : Finset V) (l : List A) (f : A → V → V → ℤ) :
    take2 S (fun x y => (l.map (fun a => f a x y)).sum) =
      (l.map (fun a => take2 S (f a))).sum := by
  induction l with
  | nil => simp [take2,take1]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,total2_add,ih]

theorem four_list {A : Type} (S : Finset V) (l : List A) (f : A → V → V → V → V → ℤ) :
    take4 S (fun x y z w => (l.map (fun a => f a x y z w)).sum) =
      (l.map (fun a => take4 S (f a))).sum := by
  induction l with
  | nil => simp [take4,take3,take2,take1]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,total4_add,ih]

def backFive (u : Fin 7 → V) (i : Fin 5) := u i.succ.succ

noncomputable def flag (u : Fin 5 → V) (a : Factor) (x y : V) :=
  a.val (arm G u x) (arm G (prepend x u) y)

theorem flag_symm (u : Fin 5 → V) {a : Factor} (h : a.Ok) (x y : V) :
    flag G u a x y = flag G u a y x := by
  rw [flag,flag,arm_prepend,arm_prepend,edgeB_comm G x y]
  exact Factor.symmetric h (arm_lt G u x) (arm_lt G u y) _

theorem behind (u : Fin 5 → V) (x y : V) :
    backFive (prepend y (prepend x u)) = u := by
  funext i
  simp [backFive,prepend_succ]

theorem arm_div (u : Fin b → V) (x y : V) :
    arm G (prepend x u) y / 2 = arm G u y := by
  rw [arm_prepend]
  cases edgeB G x y <;> simp
  omega

end

noncomputable def pairRest (M : List Factor) (x y : ℕ) (t : Fin 7 → V) : ℤ :=
  take2 (rest t) fun z w =>
    (M.map fun a => pairScore (a.val x y)
      (a.val (y/2) (arm G (prepend (t 0) (backFive t)) z))
      (flag G (backFive t) a z w)).sum

theorem pair_positive (hn : Fintype.card V = 25) (u : Fin 5 → V)
    (hu : Function.Injective u) {M : List Factor} (hm : Safe M) :
    0 ≤ take2 (rest u) (fun x y => pairRest G M (arm G u x)
      (arm G (prepend x u) y) (prepend y (prepend x u))) := by
  let f (a : Factor) (x y z w : V) := pairScore (flag G u a x y)
    (flag G u a y z) (flag G u a z w)
  have eq : take2 (rest u) (fun x y => pairRest G M (arm G u x)
      (arm G (prepend x u) y) (prepend y (prepend x u))) =
      take4 (rest u) (fun x y z w => (M.map fun a => f a x y z w).sum) := by
    simp only [pairRest,rest_prepend,behind,prepend_zero,arm_div]
    rfl
  have hs : (rest u).card = 20 := by rw [card_rest u hu,hn]
  rw [eq,four_list _ _ f]
  refine map_nonneg fun a ha => ?_
  unfold f
  rw [pair_score_sum _ hs _ (flag_symm G u (hm.2 _ ha))]
  exact mul_nonneg (by decide) (sq_nonneg _)

end Erdos23.N5.Tower
