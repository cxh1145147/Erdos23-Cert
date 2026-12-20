import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a105b105 : Region (r7.backward) 105 107 := by
  apply region_ok
  decide +kernel

theorem back7a105 : Region (r7.backward) 105 107 :=
  back7a105b105


end Erdos23.N5.Tower.Data
