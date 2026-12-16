import Erdos23

open scoped Classical

#check (Erdos23.erdos_23_le_three : ∀ n ≤ 3, Erdos23.Erdos23At n)
#check (Erdos23.erdos_23_n0 : Erdos23.Erdos23At 0)
#check (Erdos23.hasCut_of_card_five :
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 5 → G.CliqueFree 3 → Erdos23.HasCut G 1)
#check (Erdos23.erdos_23_n1 : Erdos23.Erdos23At 1)
#check (Erdos23.erdos_23_n1_tight : Erdos23.Erdos23TightAt 1)
#check (Erdos23.hasCut_of_card_ten :
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 10 → G.CliqueFree 3 → Erdos23.HasCut G 4)
#check (Erdos23.erdos_23_n2 : Erdos23.Erdos23At 2)
#check (Erdos23.hasCut_of_card_fifteen :
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 15 → G.CliqueFree 3 → Erdos23.HasCut G 9)
#check (Erdos23.erdos_23_n3 : Erdos23.Erdos23At 3)
#check (Erdos23.blowupC5_cliqueFree_three : ∀ n : ℕ, (Erdos23.blowupC5 n).CliqueFree 3)
#check (Erdos23.blowupC5_tight : Erdos23.BlowupC5TightStmt)
#check (Erdos23.erdos_23_tight_all : ∀ n : ℕ, Erdos23.Erdos23TightAt n)
#check (Erdos23.erdos_23_n3_tight : Erdos23.Erdos23TightAt 3)
#check (Erdos23.blowupC5_pentagon_partition :
  ∀ n : ℕ,
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin n × Fin n)) (Erdos23.pentagonEdges n) ∧
    (∀ p : Fin n × Fin n, (Erdos23.pentagonEdges n p).card = 5) ∧
    Finset.univ.biUnion (Erdos23.pentagonEdges n) = (Erdos23.blowupC5 n).edgeFinset ∧
    (Erdos23.blowupC5 n).edgeFinset.card = 5 * n ^ 2)
#check (Erdos23.blowupC5_upper_exact :
  ∀ n : ℕ, ∃ H : SimpleGraph (ZMod 5 × Fin n),
    H ≤ Erdos23.blowupC5 n ∧ H.IsBipartite ∧
    ((Erdos23.blowupC5 n).edgeFinset \ H.edgeFinset).card = n ^ 2)
#print axioms Erdos23.erdos_23_n0
#print axioms Erdos23.hasCut_of_card_five
#print axioms Erdos23.erdos_23_n1
#print axioms Erdos23.erdos_23_n1_tight
#print axioms Erdos23.hasCut_of_card_ten
#print axioms Erdos23.erdos_23_n2
#print axioms Erdos23.hasCut_of_card_fifteen
#print axioms Erdos23.erdos_23_n3
#print axioms Erdos23.erdos_23_le_three
#print axioms Erdos23.blowupC5_cliqueFree_three
#print axioms Erdos23.blowupC5_tight
#print axioms Erdos23.erdos_23_tight_all
#print axioms Erdos23.erdos_23_n3_tight
#print axioms Erdos23.blowupC5_pentagon_partition
#print axioms Erdos23.blowupC5_upper_exact
