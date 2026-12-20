import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a95b95 : Region (r7.backward) 95 99 := by
  apply region_ok
  decide +kernel

theorem back7a95b99 : Region (r7.backward) 99 100 := by
  apply region_ok
  decide +kernel

theorem back7a95b100 : Region (r7.backward) 100 102 := by
  apply region_ok
  decide +kernel

theorem back7a95b102 : Region (r7.backward) 102 104 := by
  apply region_ok
  decide +kernel

theorem back7a95b104 : Region (r7.backward) 104 105 := by
  apply region_ok
  decide +kernel

theorem back7a95 : Region (r7.backward) 95 105 :=
  (region_join (region_join back7a95b95 back7a95b99) (region_join back7a95b100 (region_join back7a95b102 back7a95b104)))


end Erdos23.N5.Tower.Data
