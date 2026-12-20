import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a79b79 : Region (r7.backward) 79 81 := by
  apply region_ok
  decide +kernel

theorem back7a79b81 : Region (r7.backward) 81 82 := by
  apply region_ok
  decide +kernel

theorem back7a79b82 : Region (r7.backward) 82 83 := by
  apply region_ok
  decide +kernel

theorem back7a79b83 : Region (r7.backward) 83 84 := by
  apply region_ok
  decide +kernel

theorem back7a79 : Region (r7.backward) 79 84 :=
  (region_join (region_join back7a79b79 back7a79b81) (region_join back7a79b82 back7a79b83))


end Erdos23.N5.Tower.Data
