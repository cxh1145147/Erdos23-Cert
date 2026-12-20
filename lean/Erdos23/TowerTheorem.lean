import Erdos23.TowerFinish
import Erdos23.TowerTables
import Erdos23.TowerSound
import Erdos23.TowerChecked8
import Erdos23.BlowupC5

/-!
# Erdős 23 at n = 5

A single order-nine integer certificate. The proof of the upper bound uses
no degree split, no call to the case n = 4, and no external solver result.
-/
namespace Erdos23
open SimpleGraph
open scoped Classical
open N5.Tower N5.Tower.Data
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

variable {V : Type} [Fintype V]

private theorem terminal_reached (G : SimpleGraph V) (hn : Fintype.card V = 25)
    (ht : G.CliqueFree 3) : Reached G 9 1897 graph9 := by
  have h0 := reach0 G graph0
  have h1 := reach_link G hn ht sound1 (by decide) h0
  have h2 := reach_link G hn ht sound2 (by decide) h1
  have h3 := reach_link G hn ht sound3 (by decide) h2
  have h4 := reach_link G hn ht sound4 (by decide) h3
  have h5 := reach_link G hn ht sound5 (by decide) h4
  have h7 := reach_join G hn ht sound7 h5
  have h8 := reach_link G hn ht sound8 (by decide) h7
  exact reach_link G hn ht sound9 (by decide) h8

/-- Every triangle-free graph of order 25 has a cut costing at most 25. -/
theorem N5.hasCut25 (G : SimpleGraph V) (hn : Fintype.card V = 25)
    (ht : G.CliqueFree 3) : HasCut G 25 := by
  by_contra hb
  have lo : 0 ≤ level7 G graph7 fees.atSeven :=
    positive7 G hn ht hb sound7 factors (fun i hi => allFactors i (Nat.zero_le _) hi)
      words (fun i hi => allWords i (Nat.zero_le _) hi) rules start7
  have hi : level7 G graph7 fees.atSeven < 0 :=
    negative7 G ht sound8 sound9 (terminal_reached G hn ht) fees allow all8 final9
  exact (not_lt_of_ge lo) hi

/-- Vertex-type independent deletion bound. -/
theorem N5.delete25 (G : SimpleGraph V) (hn : Fintype.card V = 25)
    (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  hasCut_to_bipartite G (N5.hasCut25 G hn ht)

/-- The fixed case in the unchanged Erdos23 specification. -/
theorem erdos_23_n5 : Erdos23At 5 := by
  apply erdos23At_of_hasCut
  intro G ht
  exact N5.hasCut25 G (Fintype.card_fin 25) ht

/-- Sharpness follows from the balanced five-cycle blow-up. -/
theorem erdos_23_n5_sharp : Erdos23At 5 ∧ Erdos23TightAt 5 :=
  ⟨erdos_23_n5,erdos_23_tight_all 5⟩

end Erdos23
