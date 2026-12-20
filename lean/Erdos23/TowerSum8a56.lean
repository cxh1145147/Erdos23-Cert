import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a56b56 : Region (allAt 256 finalTest) 56 57 := by
  apply region_ok
  decide +kernel

theorem check8a56b57 : Region (allAt 256 finalTest) 57 58 := by
  apply region_ok
  decide +kernel

theorem check8a56b58 : Region (allAt 256 finalTest) 58 59 := by
  apply region_ok
  decide +kernel

theorem check8a56 : Region (allAt 256 finalTest) 56 59 :=
  (region_join check8a56b56 (region_join check8a56b57 check8a56b58))


end Erdos23.N5.Tower.Data
