import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a29b29 : Region (r7.backward) 29 30 := by
  apply region_ok
  decide +kernel

theorem back7a29b30 : Region (r7.backward) 30 31 := by
  apply region_ok
  decide +kernel

theorem back7a29b31 : Region (r7.backward) 31 33 := by
  apply region_ok
  decide +kernel

theorem back7a29b33 : Region (r7.backward) 33 37 := by
  apply region_ok
  decide +kernel

theorem back7a29b37 : Region (r7.backward) 37 38 := by
  apply region_ok
  decide +kernel

theorem back7a29 : Region (r7.backward) 29 38 :=
  (region_join (region_join back7a29b29 back7a29b30) (region_join back7a29b31 (region_join back7a29b33 back7a29b37)))


end Erdos23.N5.Tower.Data
