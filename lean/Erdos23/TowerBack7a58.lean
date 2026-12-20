import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a58b58 : Region (r7.backward) 58 59 := by
  apply region_ok
  decide +kernel

theorem back7a58b59 : Region (r7.backward) 59 60 := by
  apply region_ok
  decide +kernel

theorem back7a58b60 : Region (r7.backward) 60 61 := by
  apply region_ok
  decide +kernel

theorem back7a58b61 : Region (r7.backward) 61 62 := by
  apply region_ok
  decide +kernel

theorem back7a58b62 : Region (r7.backward) 62 63 := by
  apply region_ok
  decide +kernel

theorem back7a58 : Region (r7.backward) 58 63 :=
  (region_join (region_join back7a58b58 back7a58b59) (region_join back7a58b60 (region_join back7a58b61 back7a58b62)))


end Erdos23.N5.Tower.Data
