import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a54b54 : Region (r7.backward) 54 55 := by
  apply region_ok
  decide +kernel

theorem back7a54b55 : Region (r7.backward) 55 56 := by
  apply region_ok
  decide +kernel

theorem back7a54b56 : Region (r7.backward) 56 57 := by
  apply region_ok
  decide +kernel

theorem back7a54b57 : Region (r7.backward) 57 58 := by
  apply region_ok
  decide +kernel

theorem back7a54 : Region (r7.backward) 54 58 :=
  (region_join (region_join back7a54b54 back7a54b55) (region_join back7a54b56 back7a54b57))


end Erdos23.N5.Tower.Data
