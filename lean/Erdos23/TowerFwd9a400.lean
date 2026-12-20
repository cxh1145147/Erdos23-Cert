import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a400b400 : Region (r9.forward) 400 409 := by
  apply region_ok
  decide +kernel

theorem forward9a400b409 : Region (r9.forward) 409 410 := by
  apply region_ok
  decide +kernel

theorem forward9a400 : Region (r9.forward) 400 410 :=
  (region_join forward9a400b400 forward9a400b409)


end Erdos23.N5.Tower.Data
