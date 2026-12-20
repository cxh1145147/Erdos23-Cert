import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a0b0 : Region (allAt 256 finalTest) 0 1 := by
  apply region_ok
  decide +kernel

theorem check8a0b1 : Region (allAt 256 finalTest) 1 2 := by
  apply region_ok
  decide +kernel

theorem check8a0b2 : Region (allAt 256 finalTest) 2 3 := by
  apply region_ok
  decide +kernel

theorem check8a0 : Region (allAt 256 finalTest) 0 3 :=
  (region_join check8a0b0 (region_join check8a0b1 check8a0b2))


end Erdos23.N5.Tower.Data
