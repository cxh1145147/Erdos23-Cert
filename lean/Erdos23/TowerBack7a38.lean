import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a38b38 : Region (r7.backward) 38 39 := by
  apply region_ok
  decide +kernel

theorem back7a38b39 : Region (r7.backward) 39 41 := by
  apply region_ok
  decide +kernel

theorem back7a38b41 : Region (r7.backward) 41 42 := by
  apply region_ok
  decide +kernel

theorem back7a38b42 : Region (r7.backward) 42 43 := by
  apply region_ok
  decide +kernel

theorem back7a38 : Region (r7.backward) 38 43 :=
  (region_join (region_join back7a38b38 back7a38b39) (region_join back7a38b41 back7a38b42))


end Erdos23.N5.Tower.Data
