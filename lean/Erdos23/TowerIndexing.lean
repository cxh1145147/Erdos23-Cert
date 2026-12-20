import Erdos23.TowerRoute
import Erdos23.TowerQuadratic

/-! Reindex a finite sum using a checked table. Forward checks prevent
omissions, backward checks rule out spurious terms and repetitions. -/
namespace Erdos23.N5.Tower
open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000

variable {A : Type}

theorem list_sum_range (l : List A) (d : A) (f : A → ℤ) :
    (l.map f).sum = ∑ k ∈ range l.length, f (l.getD k d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,sum_range_succ',List.map_cons,List.sum_cons,ih,add_comm]
    simp [List.getD_eq_getElem?_getD]

theorem at_valid {l : List A} {i : ℕ} (d : A) (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

namespace Route
variable {r : Route A}

def tags (r : Route A) (i : ℕ) := (range r.width).filter (fun s => r.accepts i s = true)

theorem from_source (h : r.Sound) {i s : ℕ} (hi : i < r.n) (hs : s ∈ r.tags i) :
    let p := addr (r.find i) s
    let a := r.atSlot p.1 p.2
    p.1 < r.m ∧ p.2 < (r.incoming p.1).length ∧ r.source a = i ∧ r.tag a = s := by
  obtain ⟨hs,ok⟩ := mem_filter.mp hs
  have q := List.all_eq_true.mp (h.1 i (Nat.zero_le _) hi) s
    (List.mem_range.mpr (mem_range.mp hs))
  simpa [ok,and_assoc] using q

theorem to_source (h : r.Sound) {j k : ℕ} (hj : j < r.m) (hk : k < (r.incoming j).length) :
    let a := r.atSlot j k
    r.source a < r.n ∧ r.tag a ∈ r.tags (r.source a) ∧
    addr (r.find (r.source a)) (r.tag a) = (j,k) ∧ r.valid j a = true := by
  have t := Bool.and_eq_true_iff.mp (h.2 j (Nat.zero_le _) hj)
  have q := List.all_eq_true.mp t.2 k (List.mem_range.mpr hk)
  simpa [tags,and_assoc] using q

theorem length_le (h : r.Sound) {j : ℕ} (hj : j < r.m) :
    (r.incoming j).length ≤ 256 := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp (h.2 j (Nat.zero_le _) hj)).1

theorem item (h : r.Sound) {j : ℕ} (hj : j < r.m) {a : A} (ha : a ∈ r.incoming j) :
    r.source a < r.n ∧ r.tag a ∈ r.tags (r.source a) ∧ r.valid j a = true := by
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ha
  have q := to_source h hj hk
  dsimp only [atSlot] at q
  rw [at_valid _ hk] at q
  exact ⟨q.1,q.2.1,q.2.2.2⟩

theorem exists_next (h : r.Sound) {i s : ℕ} (hi : i < r.n) (hs : s ∈ r.tags i) :
    ∃ j, j < r.m ∧ ∃ a ∈ r.incoming j, r.source a = i ∧ r.tag a = s ∧ r.valid j a = true := by
  obtain ⟨hj,hk,h1,h2⟩ := from_source h hi hs
  exact ⟨_,hj,_,by rw [atSlot,at_valid _ hk]; exact List.getElem_mem hk,
    h1,h2,(to_source h hj hk).2.2.2⟩

theorem reindex (h : r.Sound) (F : ℕ → ℕ → ℤ) (P : ℕ → A → ℤ)
    (agree : ∀ j, j < r.m → ∀ a ∈ r.incoming j, F (r.source a) (r.tag a) = P j a) :
    (∑ i ∈ range r.n, ∑ s ∈ r.tags i, F i s) =
      ∑ j ∈ range r.m, ((r.incoming j).map (P j)).sum := by
  let t (j : ℕ) := range (r.incoming j).length
  let f (x : Σ _ : ℕ, ℕ) := F x.1 x.2
  let g (x : Σ _ : ℕ, ℕ) := P x.1 (r.atSlot x.1 x.2)
  have right : (∑ j ∈ range r.m, ((r.incoming j).map (P j)).sum) =
      ∑ x ∈ (range r.m).sigma t, g x := by
    rw [sum_sigma]
    exact sum_congr rfl fun j _ => list_sum_range _ r.default _
  rw [right,← sum_sigma (range r.n) r.tags f]
  let u (x : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ :=
    ⟨(addr (r.find x.1) x.2).1,(addr (r.find x.1) x.2).2⟩
  let v (y : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ :=
    ⟨r.source (r.atSlot y.1 y.2),r.tag (r.atSlot y.1 y.2)⟩
  refine sum_bij' (fun x _ => u x) (fun y _ => v y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h1,h2,_,_⟩ := from_source h (mem_range.mp (mem_sigma.mp hx).1) (mem_sigma.mp hx).2
    exact mem_sigma.mpr ⟨mem_range.mpr h1,mem_range.mpr h2⟩
  · intro y hy
    have q := to_source h (mem_range.mp (mem_sigma.mp hy).1) (mem_range.mp (mem_sigma.mp hy).2)
    exact mem_sigma.mpr ⟨mem_range.mpr q.1,q.2.1⟩
  · rintro ⟨i,s⟩ hx
    have q := from_source h (mem_range.mp (mem_sigma.mp hx).1) (mem_sigma.mp hx).2
    dsimp only at q
    simp only [v,u,q.2.2.1,q.2.2.2]
  · rintro ⟨j,k⟩ hy
    have q := to_source h (mem_range.mp (mem_sigma.mp hy).1) (mem_range.mp (mem_sigma.mp hy).2)
    dsimp only at q
    simp only [u,v,q.2.2.1]
  · rintro ⟨i,s⟩ hx
    have q := from_source h (mem_range.mp (mem_sigma.mp hx).1) (mem_sigma.mp hx).2
    dsimp only at q
    have ha : r.atSlot (addr (r.find i) s).1 (addr (r.find i) s).2 ∈
        r.incoming (addr (r.find i) s).1 := by
      rw [atSlot,at_valid _ q.2.1]
      exact List.getElem_mem _
    have ha' := agree _ q.1 _ ha
    rw [q.2.2.1,q.2.2.2] at ha'
    exact ha'

end Route

end Erdos23.N5.Tower
