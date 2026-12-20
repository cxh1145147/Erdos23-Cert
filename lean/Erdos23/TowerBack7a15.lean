import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a15b15 : Region (r7.backward) 15 16 := by
  apply region_ok
  decide +kernel

theorem back7a15b16 : Region (r7.backward) 16 17 := by
  apply region_ok
  decide +kernel

theorem back7a15b17 : Region (r7.backward) 17 18 := by
  apply region_ok
  decide +kernel

theorem back7a15b18 : Region (r7.backward) 18 19 := by
  apply region_ok
  decide +kernel

theorem back7a15 : Region (r7.backward) 15 19 :=
  (region_join (region_join back7a15b15 back7a15b16) (region_join back7a15b17 back7a15b18))


end Erdos23.N5.Tower.Data
