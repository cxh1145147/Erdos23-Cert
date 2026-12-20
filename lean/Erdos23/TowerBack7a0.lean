import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a0b0 : Region (r7.backward) 0 3 := by
  apply region_ok
  decide +kernel

theorem back7a0b3 : Region (r7.backward) 3 6 := by
  apply region_ok
  decide +kernel

theorem back7a0b6 : Region (r7.backward) 6 8 := by
  apply region_ok
  decide +kernel

theorem back7a0b8 : Region (r7.backward) 8 9 := by
  apply region_ok
  decide +kernel

theorem back7a0b9 : Region (r7.backward) 9 10 := by
  apply region_ok
  decide +kernel

theorem back7a0 : Region (r7.backward) 0 10 :=
  (region_join (region_join back7a0b0 back7a0b3) (region_join back7a0b6 (region_join back7a0b8 back7a0b9)))


end Erdos23.N5.Tower.Data
