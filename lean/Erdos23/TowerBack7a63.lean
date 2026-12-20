import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a63b63 : Region (r7.backward) 63 64 := by
  apply region_ok
  decide +kernel

theorem back7a63b64 : Region (r7.backward) 64 67 := by
  apply region_ok
  decide +kernel

theorem back7a63b67 : Region (r7.backward) 67 70 := by
  apply region_ok
  decide +kernel

theorem back7a63b70 : Region (r7.backward) 70 73 := by
  apply region_ok
  decide +kernel

theorem back7a63b73 : Region (r7.backward) 73 74 := by
  apply region_ok
  decide +kernel

theorem back7a63 : Region (r7.backward) 63 74 :=
  (region_join (region_join back7a63b63 back7a63b64) (region_join back7a63b67 (region_join back7a63b70 back7a63b73)))


end Erdos23.N5.Tower.Data
