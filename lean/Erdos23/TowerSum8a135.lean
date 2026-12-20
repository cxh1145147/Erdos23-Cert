import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a135b135 : Region (allAt 256 finalTest) 135 136 := by
  apply region_ok
  decide +kernel

theorem check8a135b136 : Region (allAt 256 finalTest) 136 137 := by
  apply region_ok
  decide +kernel

theorem check8a135b137 : Region (allAt 256 finalTest) 137 138 := by
  apply region_ok
  decide +kernel

theorem check8a135b138 : Region (allAt 256 finalTest) 138 139 := by
  apply region_ok
  decide +kernel

theorem check8a135b139 : Region (allAt 256 finalTest) 139 140 := by
  apply region_ok
  decide +kernel

theorem check8a135b140 : Region (allAt 256 finalTest) 140 141 := by
  apply region_ok
  decide +kernel

theorem check8a135b141 : Region (allAt 256 finalTest) 141 142 := by
  apply region_ok
  decide +kernel

theorem check8a135b142 : Region (allAt 256 finalTest) 142 143 := by
  apply region_ok
  decide +kernel

theorem check8a135 : Region (allAt 256 finalTest) 135 143 :=
  (region_join (region_join (region_join check8a135b135 check8a135b136) (region_join check8a135b137 check8a135b138)) (region_join (region_join check8a135b139 check8a135b140) (region_join check8a135b141 check8a135b142)))


end Erdos23.N5.Tower.Data
