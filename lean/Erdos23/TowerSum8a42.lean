import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a42b42 : Region (allAt 256 finalTest) 42 43 := by
  apply region_ok
  decide +kernel

theorem check8a42b43 : Region (allAt 256 finalTest) 43 44 := by
  apply region_ok
  decide +kernel

theorem check8a42b44 : Region (allAt 256 finalTest) 44 45 := by
  apply region_ok
  decide +kernel

theorem check8a42b45 : Region (allAt 256 finalTest) 45 46 := by
  apply region_ok
  decide +kernel

theorem check8a42b46 : Region (allAt 256 finalTest) 46 47 := by
  apply region_ok
  decide +kernel

theorem check8a42b47 : Region (allAt 256 finalTest) 47 48 := by
  apply region_ok
  decide +kernel

theorem check8a42b48 : Region (allAt 256 finalTest) 48 49 := by
  apply region_ok
  decide +kernel

theorem check8a42 : Region (allAt 256 finalTest) 42 49 :=
  (region_join (region_join check8a42b42 (region_join check8a42b43 check8a42b44)) (region_join (region_join check8a42b45 check8a42b46) (region_join check8a42b47 check8a42b48)))


end Erdos23.N5.Tower.Data
