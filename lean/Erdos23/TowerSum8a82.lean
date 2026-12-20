import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a82b82 : Region (allAt 256 finalTest) 82 83 := by
  apply region_ok
  decide +kernel

theorem check8a82b83 : Region (allAt 256 finalTest) 83 84 := by
  apply region_ok
  decide +kernel

theorem check8a82b84 : Region (allAt 256 finalTest) 84 85 := by
  apply region_ok
  decide +kernel

theorem check8a82b85 : Region (allAt 256 finalTest) 85 86 := by
  apply region_ok
  decide +kernel

theorem check8a82b86 : Region (allAt 256 finalTest) 86 87 := by
  apply region_ok
  decide +kernel

theorem check8a82b87 : Region (allAt 256 finalTest) 87 88 := by
  apply region_ok
  decide +kernel

theorem check8a82b88 : Region (allAt 256 finalTest) 88 89 := by
  apply region_ok
  decide +kernel

theorem check8a82 : Region (allAt 256 finalTest) 82 89 :=
  (region_join (region_join check8a82b82 (region_join check8a82b83 check8a82b84)) (region_join (region_join check8a82b85 check8a82b86) (region_join check8a82b87 check8a82b88)))


end Erdos23.N5.Tower.Data
