import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a74b74 : Region (r7.backward) 74 75 := by
  apply region_ok
  decide +kernel

theorem back7a74b75 : Region (r7.backward) 75 76 := by
  apply region_ok
  decide +kernel

theorem back7a74b76 : Region (r7.backward) 76 77 := by
  apply region_ok
  decide +kernel

theorem back7a74b77 : Region (r7.backward) 77 78 := by
  apply region_ok
  decide +kernel

theorem back7a74b78 : Region (r7.backward) 78 79 := by
  apply region_ok
  decide +kernel

theorem back7a74 : Region (r7.backward) 74 79 :=
  (region_join (region_join back7a74b74 back7a74b75) (region_join back7a74b76 (region_join back7a74b77 back7a74b78)))


end Erdos23.N5.Tower.Data
