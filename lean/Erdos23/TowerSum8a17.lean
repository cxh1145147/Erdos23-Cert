import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a17b17 : Region (allAt 256 finalTest) 17 18 := by
  apply region_ok
  decide +kernel

theorem check8a17b18 : Region (allAt 256 finalTest) 18 19 := by
  apply region_ok
  decide +kernel

theorem check8a17b19 : Region (allAt 256 finalTest) 19 20 := by
  apply region_ok
  decide +kernel

theorem check8a17b20 : Region (allAt 256 finalTest) 20 21 := by
  apply region_ok
  decide +kernel

theorem check8a17b21 : Region (allAt 256 finalTest) 21 22 := by
  apply region_ok
  decide +kernel

theorem check8a17 : Region (allAt 256 finalTest) 17 22 :=
  (region_join (region_join check8a17b17 check8a17b18) (region_join check8a17b19 (region_join check8a17b20 check8a17b21)))


end Erdos23.N5.Tower.Data
