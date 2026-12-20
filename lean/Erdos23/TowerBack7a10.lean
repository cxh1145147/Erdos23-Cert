import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a10b10 : Region (r7.backward) 10 11 := by
  apply region_ok
  decide +kernel

theorem back7a10b11 : Region (r7.backward) 11 12 := by
  apply region_ok
  decide +kernel

theorem back7a10b12 : Region (r7.backward) 12 13 := by
  apply region_ok
  decide +kernel

theorem back7a10b13 : Region (r7.backward) 13 15 := by
  apply region_ok
  decide +kernel

theorem back7a10 : Region (r7.backward) 10 15 :=
  (region_join (region_join back7a10b10 back7a10b11) (region_join back7a10b12 back7a10b13))


end Erdos23.N5.Tower.Data
