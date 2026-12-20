import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a9b9 : Region (allAt 256 finalTest) 9 10 := by
  apply region_ok
  decide +kernel

theorem check8a9b10 : Region (allAt 256 finalTest) 10 11 := by
  apply region_ok
  decide +kernel

theorem check8a9 : Region (allAt 256 finalTest) 9 11 :=
  (region_join check8a9b9 check8a9b10)


end Erdos23.N5.Tower.Data
