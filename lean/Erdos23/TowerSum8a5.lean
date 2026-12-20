import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a5b5 : Region (allAt 256 finalTest) 5 6 := by
  apply region_ok
  decide +kernel

theorem check8a5b6 : Region (allAt 256 finalTest) 6 7 := by
  apply region_ok
  decide +kernel

theorem check8a5b7 : Region (allAt 256 finalTest) 7 8 := by
  apply region_ok
  decide +kernel

theorem check8a5b8 : Region (allAt 256 finalTest) 8 9 := by
  apply region_ok
  decide +kernel

theorem check8a5 : Region (allAt 256 finalTest) 5 9 :=
  (region_join (region_join check8a5b5 check8a5b6) (region_join check8a5b7 check8a5b8))


end Erdos23.N5.Tower.Data
