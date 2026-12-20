import Erdos23.TowerMask

/-! Combining the sums on actual vertices with the sums on finite tables.
The graph need not have any maximality or degree properties. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4500000

theorem total_congr {g : Pattern} {f h : (Fin b → V) → ℤ}
    (eq : ∀ u, Fits G g u → f u = h u) : total G g f = total G g h := by
  exact le_antisymm (total_mono G g fun u hu => (eq u hu).le)
    (total_mono G g fun u hu => (eq u hu).ge)

theorem total_list {A : Type} (g : Pattern) (L : List A) (f : A → (Fin b → V) → ℤ) :
    total G g (fun u => (L.map fun a => f a u).sum) =
      (L.map fun a => total G g (f a)).sum := by
  induction L with
  | nil => simp [total]
  | cons a L ih => simp only [List.map_cons,List.sum_cons,total_add,ih]

theorem total_transport {f : ℕ → ℕ} {g h : Pattern}
    (v : isoCheck b f g h = true) (F P : (Fin b → V) → ℤ)
    (eq : ∀ p : Equiv.Perm (Fin b), (∀ i, (p i).val = f i.val) →
      ∀ u, Fits G g u → F u = P (u ∘ p.symm)) :
    total G g F = total G h P := by
  obtain ⟨p,hp,he⟩ := iso_valid v
  rw [← total_perm G g h p he P]
  exact total_congr G (eq p hp)

def allowed (b g : ℕ) := (range (2^b)).filter fun x => eligible b g x = true
def allowedPair (g : ℕ) := (range 2048).filter fun s => pairEligible g (s%32) (s/32) = true

theorem arm_mem (ht : G.CliqueFree 3) {g : ℕ} {u : Fin b → V}
    (hu : Fits G (graph g) u) (x : V) : arm G u x ∈ allowed b g :=
  mem_filter.mpr ⟨mem_range.mpr (arm_lt G u x),eligible_arm G ht hu x⟩

theorem arms_mem (ht : G.CliqueFree 3) {g : ℕ} {u : Fin 5 → V}
    (hu : Fits G (graph g) u) (x y : V) :
    arm G u x + 32 * arm G (prepend x u) y ∈ allowedPair g := by
  have a : arm G u x < 32 := arm_lt G u x
  have c : arm G (prepend x u) y < 64 := arm_lt G (prepend x u) y
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  rw [show (arm G u x+32*arm G (prepend x u) y)%32 = arm G u x by omega,
    show (arm G u x+32*arm G (prepend x u) y)/32 = arm G (prepend x u) y by omega]
  exact pair_arm G ht hu x y

theorem single_expand (ht : G.CliqueFree 3) (g : ℕ) (F : ℕ → (Fin (b+1) → V) → ℤ) :
    total G (graph g) (fun u : Fin b → V =>
      ∑ x ∈ rest u, F (arm G u x) (prepend x u)) =
      ∑ s ∈ allowed b g, total G (grow (graph g) s) (F s) := by
  let A (s : ℕ) (u : Fin b → V) :=
    ∑ x ∈ (rest u).filter (fun x => arm G u x = s), F s (prepend x u)
  calc
    _ = total G (graph g) (fun u => ∑ s ∈ allowed b g, A s u) := by
      refine total_congr G fun u hu => ?_
      rw [← sum_fiberwise_of_maps_to (g:=arm G u) (t:=allowed b g)
        (fun x _ => arm_mem G ht hu x)]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x hx =>
        by rw [(mem_filter.mp hx).2]
    _ = _ := by
      rw [total_sum G _ _ A]
      exact sum_congr rfl fun s hs => (total_grow G _ (mem_range.mp (mem_filter.mp hs).1) _).symm

theorem pair_expand (ht : G.CliqueFree 3) (g : ℕ) (F : ℕ → ℕ → (Fin 7 → V) → ℤ) :
    total G (graph g) (fun u : Fin 5 → V =>
      take2 (rest u) (fun x y => F (arm G u x) (arm G (prepend x u) y)
        (prepend y (prepend x u)))) =
      ∑ s ∈ allowedPair g,
        total G (grow (grow (graph g) (s%32)) (s/32)) (F (s%32) (s/32)) := by
  let A (s : ℕ) (u : Fin 5 → V) :=
    ∑ x ∈ (rest u).filter (fun x => arm G u x = s%32),
      ∑ y ∈ (rest (prepend x u)).filter (fun y => arm G (prepend x u) y = s/32),
        F (s%32) (s/32) (prepend y (prepend x u))
  calc
    _ = total G (graph g) (fun u => ∑ s ∈ allowedPair g, A s u) := by
      refine total_congr G fun u hu => ?_
      unfold take2 take1 A
      simp only [rest_prepend,sum_filter]
      have distribute (P : Prop) [Decidable P] (U : Finset V) (f : V → ℤ) :
          (if P then ∑ t ∈ U, f t else 0) = ∑ t ∈ U, if P then f t else 0 := by
        by_cases h : P <;> simp [h]
      simp_rw [distribute]
      rw [sum_comm (s := allowedPair g)]
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm (s := allowedPair g)]
      refine sum_congr rfl fun y hy => ?_
      let q := arm G u x + 32 * arm G (prepend x u) y
      have hm : q ∈ allowedPair g := arms_mem G ht hu x y
      have h1 : arm G u x < 32 := arm_lt G u x
      have hp : q%32 = arm G u x := by unfold q; omega
      have hq : q/32 = arm G (prepend x u) y := by unfold q; omega
      rw [sum_eq_single_of_mem q hm]
      · simp [hp,hq]
      · intro s _ hs
        unfold q at hs
        split
        · split <;> first | rfl | omega
        · rfl
    _ = _ := by
      rw [total_sum G _ _ A]
      refine sum_congr rfl fun s hs => ?_
      have hi := mem_range.mp (mem_filter.mp hs).1
      rw [total_grow G (b:=6) _ (show s/32 < 2^6 by omega),
        total_grow G (b:=5) _ (show s%32 < 2^5 by omega)]

end Erdos23.N5.Tower
