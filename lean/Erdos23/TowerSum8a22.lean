import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a22b22 : Region (allAt 256 finalTest) 22 23 := by
  apply region_ok
  decide +kernel

theorem check8a22b23 : Region (allAt 256 finalTest) 23 24 := by
  apply region_ok
  decide +kernel

theorem check8a22b24 : Region (allAt 256 finalTest) 24 25 := by
  apply region_ok
  decide +kernel

theorem check8a22 : Region (allAt 256 finalTest) 22 25 :=
  (region_join check8a22b22 (region_join check8a22b23 check8a22b24))


end Erdos23.N5.Tower.Data
