import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a13b13 : Region (allAt 256 finalTest) 13 14 := by
  apply region_ok
  decide +kernel

theorem check8a13b14 : Region (allAt 256 finalTest) 14 15 := by
  apply region_ok
  decide +kernel

theorem check8a13b15 : Region (allAt 256 finalTest) 15 16 := by
  apply region_ok
  decide +kernel

theorem check8a13b16 : Region (allAt 256 finalTest) 16 17 := by
  apply region_ok
  decide +kernel

theorem check8a13 : Region (allAt 256 finalTest) 13 17 :=
  (region_join (region_join check8a13b13 check8a13b14) (region_join check8a13b15 check8a13b16))


end Erdos23.N5.Tower.Data
