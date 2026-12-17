import Erdos23

open scoped Classical

#check (Erdos23.erdos_23_le_three : ∀ n ≤ 3, Erdos23.Erdos23At n)
#check (Erdos23.erdos_23_le_four : ∀ n ≤ 4, Erdos23.Erdos23At n)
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
#check (Erdos23.hasCut_of_card_twenty :
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Fintype.card V = 20 → G.CliqueFree 3 → Erdos23.HasCut G 16)
#check (Erdos23.erdos_23_n4 : Erdos23.Erdos23At 4)
#check (Erdos23.blowupC5_cliqueFree_three : ∀ n : ℕ, (Erdos23.blowupC5 n).CliqueFree 3)
#check (Erdos23.blowupC5_tight : Erdos23.BlowupC5TightStmt)
#check (Erdos23.erdos_23_tight_all : ∀ n : ℕ, Erdos23.Erdos23TightAt n)
#check (Erdos23.erdos_23_n3_tight : Erdos23.Erdos23TightAt 3)
#check (Erdos23.erdos_23_n4_tight : Erdos23.Erdos23TightAt 4)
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
#check (Erdos23.genCheck_sound :
  ∀ {D p k m : ℕ} {z : Erdos23.RootProfile} {pred : Erdos23.RootProfile → Bool},
    D ≤ 8 → Erdos23.ValidProfile D p k m z → Erdos23.okBool D k m z = true →
    Erdos23.profileCheck D p k m pred = true → pred z = true)
#check (Erdos23.d7_opt_root_classified :
  ∀ {k m q : ℕ} {z : Erdos23.RootProfile},
    k ≤ 10 → 58 ≤ m → m ≤ 69 → 1 ≤ q → q ≤ 19 → 2 * m ≤ 120 + q →
    Erdos23.ValidProfile 7 0 k m z → Erdos23.okBool 7 k m z = true →
    q ≤ 8 + Erdos23.count7 z → 8 + Erdos23.count7 z - q ≤ 7 →
    8 + Erdos23.count7 z - q ≤ 66 + k - m →
    66 + k - m ≤ 7 * (8 + Erdos23.count7 z - q) →
    q * (66 + k - m) ≤ 6 * (140 - 2 * m) - 2 * (120 + q - 2 * m) →
    k = 3 ∧ (m, q, z) ∈ Erdos23.opt7Profiles)
#check (Erdos23.d7_arb_root_bounds :
  ∀ {k m q : ℕ} {z : Erdos23.RootProfile},
    k ≤ 10 → Erdos23.sevenParams m q →
    Erdos23.ValidProfile 7 0 k m z → Erdos23.okBool 7 k m z = true →
    q ≤ 8 + Erdos23.count7 z → 8 + Erdos23.count7 z - q ≤ 7 →
    8 + Erdos23.count7 z - q ≤ 66 + k - m →
    66 + k - m ≤ 7 * (8 + Erdos23.count7 z - q) →
    (∀ x ∈ z, x.1 = 7 → 2 ≤ x.2 ∧ (m = 69 → 3 ≤ x.2)) ∧
    z.count (7, 2) ≤ (if m = 67 then 1 else if m = 68 then 2 else 0))
#check (Erdos23.d8_min_r8_ge_three :
  ∀ {p k m : ℕ} {z : Erdos23.RootProfile},
    1 ≤ p → p ≤ 5 → k ≤ 8 → m ≤ 72 → m ≤ 68 + p - k →
    Erdos23.ValidProfile 8 p k m z → Erdos23.okBool 8 k m z = true →
    ∀ x ∈ z, x.1 = 8 → 3 ≤ x.2)
#check (Erdos23.d8_local_filter_classified :
  ∀ {p k m : ℕ} {z : Erdos23.RootProfile},
    1 ≤ p → p ≤ 5 → k ≤ 8 → m ≤ 72 → m ≤ 68 + p - k →
    Erdos23.ValidProfile 8 p k m z → Erdos23.okBool 8 k m z = true →
    17 + 8 * (p + 1) ≤ m → Erdos23.LocalFilter8 p k m z →
    (m, k, z) ∈ Erdos23.surv8Profiles p)
#check (Erdos23.d8_global_verify :
  ∀ {p m n : ℕ} {U : List ℕ},
    1 ≤ p → p ≤ 5 → 2 * m - 120 - 2 * (p + 1) ≤ n → n ≤ 20 - (p + 1) →
    U.Pairwise (· ≥ ·) → U.length = p + 1 → U.sum ≤ n →
    Erdos23.globalCost8 n U ≤ m - 17 - 8 * (p + 1) →
    (∀ u ∈ U, ∃ k z, Erdos23.Matches8 p m n U u k z) →
    p = 3 ∧ m = 67 ∧ n = 7 ∧ U = [3, 3, 0, 0] ∧
    ∀ u k z, Erdos23.Matches8 p m n U u k z → Erdos23.finalShape8 u k z)
#check (Erdos23.capacity_bound_necessary_at_u_zero :
  ∃ z : Erdos23.RootProfile,
    Erdos23.ValidProfile 8 3 2 67 z ∧ Erdos23.okBool 8 2 67 z = true ∧
    17 ≤ Erdos23.greedyL (Erdos23.low8 z) ∧ Erdos23.count7 (Erdos23.low8 z) = 7 ∧
    Erdos23.capL 3 (Erdos23.low8 z) + 7 < (Erdos23.high8 z).sum ∧
    (67, 2, z) ∉ Erdos23.surv8Profiles 3)
#print axioms Erdos23.erdos_23_n0
#print axioms Erdos23.hasCut_of_card_five
#print axioms Erdos23.erdos_23_n1
#print axioms Erdos23.erdos_23_n1_tight
#print axioms Erdos23.hasCut_of_card_ten
#print axioms Erdos23.erdos_23_n2
#print axioms Erdos23.hasCut_of_card_fifteen
#print axioms Erdos23.erdos_23_n3
#print axioms Erdos23.erdos_23_le_three
#print axioms Erdos23.hasCut_of_card_twenty
#print axioms Erdos23.erdos_23_n4
#print axioms Erdos23.erdos_23_le_four
#print axioms Erdos23.blowupC5_cliqueFree_three
#print axioms Erdos23.blowupC5_tight
#print axioms Erdos23.erdos_23_tight_all
#print axioms Erdos23.erdos_23_n3_tight
#print axioms Erdos23.erdos_23_n4_tight
#print axioms Erdos23.blowupC5_pentagon_partition
#print axioms Erdos23.blowupC5_upper_exact
#print axioms Erdos23.genCheck_sound
#print axioms Erdos23.d7_opt_root_classified
#print axioms Erdos23.d7_arb_root_bounds
#print axioms Erdos23.d8_min_r8_ge_three
#print axioms Erdos23.d8_local_filter_classified
#print axioms Erdos23.d8_global_verify
#print axioms Erdos23.capacity_bound_necessary_at_u_zero
