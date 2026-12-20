import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a43b43 : Region (r7.backward) 43 44 := by
  apply region_ok
  decide +kernel

theorem back7a43b44 : Region (r7.backward) 44 45 := by
  apply region_ok
  decide +kernel

theorem back7a43b45 : Region (r7.backward) 45 46 := by
  apply region_ok
  decide +kernel

theorem back7a43b46 : Region (r7.backward) 46 47 := by
  apply region_ok
  decide +kernel

theorem back7a43b47 : Region (r7.backward) 47 48 := by
  apply region_ok
  decide +kernel

theorem back7a43 : Region (r7.backward) 43 48 :=
  (region_join (region_join back7a43b43 back7a43b44) (region_join back7a43b45 (region_join back7a43b46 back7a43b47)))


end Erdos23.N5.Tower.Data
