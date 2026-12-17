import Erdos23.CaseN12
import Erdos23.BlowupC5
import Erdos23.CaseN4LowHigh
import Erdos23.CaseN4Six
import Erdos23.CaseN4Seven
import Erdos23.CaseN4Eight
import Erdos23.CaseN4Nine

/-! The twenty-vertex case (`n = 4`) of Erdős #23, assembling all maximum-degree branches. -/

namespace Erdos23

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem hasCut_of_card_twenty (hn : Fintype.card V = 20) (ht : G.CliqueFree 3) :
    HasCut G 16 := by
  by_contra hbad
  have hne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ, hn]; decide)
  obtain ⟨v, _, hm⟩ := univ.exists_max_image (fun x => G.degree x) hne
  have hmax (x : V) := hm x (mem_univ x)
  rcases (show G.degree v ≤ 4 ∨ G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 ∨
      G.degree v = 8 ∨ G.degree v = 9 ∨ G.degree v = 10 ∨ 11 ≤ G.degree v by omega) with
    h | h | h | h | h | h | h | h
  · exact no_counterexample_n4_max_le_four G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_five G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_six G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_seven G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_eight G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_nine G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_ten G hn ht hbad v hmax h
  · exact no_counterexample_n4_max_ge_eleven G hn ht hbad v hmax h

private theorem hasCut_twenty (F : SimpleGraph (Fin 20)) (ht : F.CliqueFree 3) : HasCut F 16 :=
  hasCut_of_card_twenty F (Fintype.card_fin 20) ht

theorem erdos_23_n4 : Erdos23At 4 :=
  erdos23At_of_hasCut 4 hasCut_twenty

theorem erdos_23_le_four : ∀ n ≤ 4, Erdos23At n := by
  intro n hn
  rcases (show n ≤ 3 ∨ n = 4 by omega) with h | rfl
  · exact erdos_23_le_three n h
  · exact erdos_23_n4

theorem erdos_23_n4_tight : Erdos23TightAt 4 :=
  erdos_23_tight_all 4

end Erdos23
