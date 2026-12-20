import Erdos23.TowerTheorem

open Erdos23
open scoped Classical

-- Match the frozen assertion and its sharpness companion.
example : Erdos23At 5 := erdos_23_n5
example : Erdos23At 5 ∧ Erdos23TightAt 5 := erdos_23_n5_sharp

-- The exact 25-vertex upper and lower bound statements.
example : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  erdos_23_n5

example : ∃ G : SimpleGraph (Fin 25), G.CliqueFree 3 ∧
    ∀ H : SimpleGraph (Fin 25), H ≤ G → H.IsBipartite →
      25 ≤ (G.edgeFinset \ H.edgeFinset).card :=
  erdos_23_n5_sharp.2

-- Both inequalities on the specific graph in the proof.
example : (blowupC5 5).CliqueFree 3 ∧
    (∀ H : SimpleGraph (ZMod 5 × Fin 5), H ≤ blowupC5 5 → H.IsBipartite →
      25 ≤ ((blowupC5 5).edgeFinset \ H.edgeFinset).card) ∧
    ∃ H : SimpleGraph (ZMod 5 × Fin 5), H ≤ blowupC5 5 ∧ H.IsBipartite ∧
      ((blowupC5 5).edgeFinset \ H.edgeFinset).card = 25 :=
  ⟨blowupC5_cliqueFree_three 5,blowupC5_tight 5 (by decide),blowupC5_upper_exact 5⟩

-- A direct check of the graph statement, independent of the name Erdos23At.
example (V : Type) [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V = 25)
    (ht : G.CliqueFree 3) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 :=
  N5.delete25 G hn ht

#print axioms N5.hasCut25
#print axioms N5.delete25
#print axioms erdos_23_n5
#print axioms erdos_23_n5_sharp
#print axioms erdos_23_tight_all
