import Erdos23.TowerExpand

/-! Push a sum through a checked layer. No orbit sizes are needed. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4500000

variable {n m : ℕ} {D E : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
  {L : ℕ → List Link} {J : ℕ → List Join}

theorem link_info (h : (links b n m D E L R).Sound) {j : ℕ} (hj : j < m)
    {a : Link} (ha : a ∈ L j) :
    a.src < n ∧ a.s ∈ allowed b (D a.src) ∧
    isoCheck (b+1) a.idx (grow (graph (D a.src)) a.s) (graph (E j)) = true := by
  rw [grow_eq]
  exact Route.item h hj ha

theorem join_info (h : (joins D E J R).Sound) {j : ℕ} (hj : j < 107)
    {a : Join} (ha : a ∈ J j) :
    a.src < 14 ∧ a.x < 32 ∧ a.y < 64 ∧ ValidSwaps a.swaps ∧
    isoCheck 7 a.idx (grow (grow (graph (D a.src)) a.x) a.y) (graph (E j)) = true := by
  have q := Route.item h hj (a:=a) ha
  refine ⟨q.1,?_⟩
  rw [grow_eq,grow_eq]
  simpa only [joins,Bool.and_eq_true,decide_eq_true_eq,ValidSwaps,and_assoc] using q.2.2

theorem sum_links (ht : G.CliqueFree 3) (h : (links b n m D E L R).Sound)
    (F : ℕ → ℕ → (Fin (b+1) → V) → ℤ) (P : ℕ → Link → (Fin (b+1) → V) → ℤ)
    (eq : ∀ j, j < m → ∀ a ∈ L j, ∀ p : Equiv.Perm (Fin (b+1)),
      (∀ i, (p i).val = a.idx i.val) → ∀ u, Fits G (grow (graph (D a.src)) a.s) u →
        F a.src a.s u = P j a (u ∘ p.symm)) :
    (∑ i ∈ range n, total G (graph (D i)) (fun u : Fin b → V =>
      ∑ x ∈ rest u, F i (arm G u x) (prepend x u))) =
    ∑ j ∈ range m, total G (graph (E j)) (fun t : Fin (b+1) → V =>
      ((L j).map fun a => P j a t).sum) := by
  simp only [single_expand G ht, total_list]
  apply Route.reindex h (fun i s => total G (grow (graph (D i)) s) (F i s))
    (fun j a => total G (graph (E j)) (P j a))
  intro j hj a ha
  exact total_transport G (link_info h hj ha).2.2 _ _ (eq j hj a ha)

theorem sum_joins (ht : G.CliqueFree 3) (h : (joins D E J R).Sound)
    (F : ℕ → ℕ → ℕ → (Fin 7 → V) → ℤ) (P : ℕ → Join → (Fin 7 → V) → ℤ)
    (eq : ∀ j, j < 107 → ∀ a ∈ J j, ∀ p : Equiv.Perm (Fin 7),
      (∀ i, (p i).val = a.idx i.val) → ∀ u,
        Fits G (grow (grow (graph (D a.src)) a.x) a.y) u →
        F a.src a.x a.y u = P j a (u ∘ p.symm)) :
    (∑ i ∈ range 14, total G (graph (D i)) (fun u : Fin 5 → V =>
      take2 (rest u) fun x y => F i (arm G u x) (arm G (prepend x u) y)
        (prepend y (prepend x u)))) =
    ∑ j ∈ range 107, total G (graph (E j)) (fun t : Fin 7 → V =>
      ((J j).map fun a => P j a t).sum) := by
  simp only [pair_expand G ht,total_list]
  apply Route.reindex h (fun i s => total G (grow (grow (graph (D i)) (s%32)) (s/32))
    (F i (s%32) (s/32))) (fun j a => total G (graph (E j)) (P j a))
  intro j hj a ha
  obtain ⟨_,hx,_,_,v⟩ := join_info h hj ha
  change total G (grow (grow (graph (D a.src)) ((a.x+32*a.y)%32)) ((a.x+32*a.y)/32))
    (F a.src ((a.x+32*a.y)%32) ((a.x+32*a.y)/32)) = _
  rw [show (a.x+32*a.y)%32=a.x by omega,show (a.x+32*a.y)/32=a.y by omega]
  exact total_transport G v _ _ (eq j hj a ha)

end Erdos23.N5.Tower
