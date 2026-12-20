import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a22b22 : Region (r7.backward) 22 23 := by
  apply region_ok
  decide +kernel

theorem back7a22b23 : Region (r7.backward) 23 24 := by
  apply region_ok
  decide +kernel

theorem back7a22b24 : Region (r7.backward) 24 26 := by
  apply region_ok
  decide +kernel

theorem back7a22b26 : Region (r7.backward) 26 27 := by
  apply region_ok
  decide +kernel

theorem back7a22b27 : Region (r7.backward) 27 28 := by
  apply region_ok
  decide +kernel

theorem back7a22b28 : Region (r7.backward) 28 29 := by
  apply region_ok
  decide +kernel

theorem back7a22 : Region (r7.backward) 22 29 :=
  (region_join (region_join back7a22b22 (region_join back7a22b23 back7a22b24)) (region_join back7a22b26 (region_join back7a22b27 back7a22b28)))


end Erdos23.N5.Tower.Data
