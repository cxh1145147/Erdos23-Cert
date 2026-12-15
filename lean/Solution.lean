module

public import Erdos23

/-!
# Solution Module for Palomar / Comparator Verification

Re-exports all proved declarations from `Erdos23` corresponding to `Challenge.lean`.
All declarations are kernel-verified with zero `sorry` and only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
-/

public section

namespace Erdos23

#check @erdos_23_n0
#check @erdos_23_n1
#check @erdos_23_n2
#check @erdos_23_n3
#check @erdos_23_le_three
#check @blowupC5_cliqueFree_three
#check @blowupC5_tight
#check @erdos_23_tight_all
#check @erdos_23_n2_tight
#check @erdos_23_n3_tight
#check @erdos_23_n5_tight

end Erdos23
