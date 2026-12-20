import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a70b70 : Region (allAt 256 finalTest) 70 71 := by
  apply region_ok
  decide +kernel

theorem check8a70b71 : Region (allAt 256 finalTest) 71 72 := by
  apply region_ok
  decide +kernel

theorem check8a70b72 : Region (allAt 256 finalTest) 72 73 := by
  apply region_ok
  decide +kernel

theorem check8a70b73 : Region (allAt 256 finalTest) 73 74 := by
  apply region_ok
  decide +kernel

theorem check8a70b74 : Region (allAt 256 finalTest) 74 75 := by
  apply region_ok
  decide +kernel

theorem check8a70b75 : Region (allAt 256 finalTest) 75 76 := by
  apply region_ok
  decide +kernel

theorem check8a70b76 : Region (allAt 256 finalTest) 76 77 := by
  apply region_ok
  decide +kernel

theorem check8a70b77 : Region (allAt 256 finalTest) 77 78 := by
  apply region_ok
  decide +kernel

theorem check8a70 : Region (allAt 256 finalTest) 70 78 :=
  (region_join (region_join (region_join check8a70b70 check8a70b71) (region_join check8a70b72 check8a70b73)) (region_join (region_join check8a70b74 check8a70b75) (region_join check8a70b76 check8a70b77)))


end Erdos23.N5.Tower.Data
