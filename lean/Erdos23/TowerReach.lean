import Erdos23.TowerTransfer

/-! An actual embedding reaches at least one terminal entry. This only
uses forward coverage and checked permutations, never a catalogue theorem. -/
namespace Erdos23.N5.Tower
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : Type} [Fintype V] (G : SimpleGraph V) {b : ℕ}

set_option maxHeartbeats 4000000

variable {n m : ℕ} {D E : ℕ → ℕ} {R : ℕ → ℕ → ℕ}
  {L : ℕ → List Link} {J : ℕ → List Join}

def Reached (b n : ℕ) (D : ℕ → ℕ) : Prop :=
  ∃ i, i < n ∧ ∃ u : Fin b → V, Fits G (graph (D i)) u

omit [Fintype V] in
theorem reach0 (D : ℕ → ℕ) : Reached G 0 1 D :=
  ⟨0,by decide,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem fresh (hn : Fintype.card V = 25) (hb : b < 25) {u : Fin b → V}
    (hu : Function.Injective u) : ∃ x, x ∈ rest u := by
  apply card_pos.mp
  rw [card_rest u hu,hn]
  omega

theorem reach_link (hn : Fintype.card V = 25) (ht : G.CliqueFree 3)
    (h : (links b n m D E L R).Sound) (hb : b < 25) (before : Reached G b n D) :
    Reached G (b+1) m E := by
  obtain ⟨i,hi,u,hu⟩ := before
  obtain ⟨x,hx⟩ := fresh hn hb hu.1
  obtain ⟨j,hj,a,ha,hs,he,_⟩ :=
    Route.exists_next h (i:=i) (s:=arm G u x) hi (arm_mem G ht hu x)
  change a.src = i at hs
  change a.s = arm G u x at he
  have e := (link_info h hj ha).2.2
  rw [hs,he] at e
  obtain ⟨p,_,hp⟩ := iso_valid e
  have hv := (fits_prepend G u x _ (arm_lt G u x)).mpr ⟨hu,hx,rfl⟩
  exact ⟨j,hj,_,fits_iso G hv p hp⟩

theorem reach_join (hn : Fintype.card V = 25) (ht : G.CliqueFree 3)
    (h : (joins D E J R).Sound) (before : Reached G 5 14 D) :
    Reached G 7 107 E := by
  obtain ⟨i,hi,u,hu⟩ := before
  obtain ⟨x,hx⟩ := fresh hn (by decide : 5 < 25) hu.1
  have hv := (fits_prepend G u x _ (arm_lt G u x)).mpr ⟨hu,hx,rfl⟩
  obtain ⟨y,hy⟩ := fresh hn (by decide : 6 < 25) hv.1
  have hw := (fits_prepend G (prepend x u) y _ (arm_lt G (prepend x u) y)).mpr ⟨hv,hy,rfl⟩
  obtain ⟨j,hj,a,ha,hs,he,_⟩ :=
    Route.exists_next h (i:=i) (s:=arm G u x+32*arm G (prepend x u) y) hi (arms_mem G ht hu x y)
  change a.src = i at hs
  change a.x + 32*a.y = arm G u x + 32*arm G (prepend x u) y at he
  obtain ⟨_,hl,_,_,e⟩ := join_info h hj ha
  have hl' : arm G u x < 32 := arm_lt G u x
  rw [hs,show a.x = arm G u x by omega,show a.y = arm G (prepend x u) y by omega] at e
  obtain ⟨p,_,hp⟩ := iso_valid e
  exact ⟨j,hj,_,fits_iso G hw p hp⟩

theorem neg_end (hit : Reached G b n D) (f : ℕ → ℤ) (hf : ∀ j, j < n → f j < 0) :
    (∑ j ∈ range n, total G (graph (D j)) (fun _ : Fin b → V => f j)) < 0 := by
  obtain ⟨i,hi,u,hu⟩ := hit
  have le (j) (hj : j ∈ range n) (t : Fin b → V) (_ht : t ∈ univ) :
      (if Fits G (graph (D j)) t then f j else 0) ≤ 0 := by
    split
    · exact (hf j (mem_range.mp hj)).le
    · exact le_rfl
  refine sum_neg' (fun j hj => sum_nonpos (le j hj)) ⟨i,mem_range.mpr hi,?_⟩
  refine sum_neg' (le i (mem_range.mpr hi)) ⟨u,mem_univ _,?_⟩
  simpa [hu] using hf i hi

end Erdos23.N5.Tower
