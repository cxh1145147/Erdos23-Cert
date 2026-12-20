import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a19b19 : Region (r7.backward) 19 20 := by
  apply region_ok
  decide +kernel

theorem back7a19b20 : Region (r7.backward) 20 21 := by
  apply region_ok
  decide +kernel

theorem back7a19b21 : Region (r7.backward) 21 22 := by
  apply region_ok
  decide +kernel

theorem back7a19 : Region (r7.backward) 19 22 :=
  (region_join back7a19b19 (region_join back7a19b20 back7a19b21))


end Erdos23.N5.Tower.Data
