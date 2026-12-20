import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a37b37 : Region (allAt 256 finalTest) 37 38 := by
  apply region_ok
  decide +kernel

theorem check8a37b38 : Region (allAt 256 finalTest) 38 39 := by
  apply region_ok
  decide +kernel

theorem check8a37b39 : Region (allAt 256 finalTest) 39 40 := by
  apply region_ok
  decide +kernel

theorem check8a37b40 : Region (allAt 256 finalTest) 40 41 := by
  apply region_ok
  decide +kernel

theorem check8a37b41 : Region (allAt 256 finalTest) 41 42 := by
  apply region_ok
  decide +kernel

theorem check8a37 : Region (allAt 256 finalTest) 37 42 :=
  (region_join (region_join check8a37b37 check8a37b38) (region_join check8a37b39 (region_join check8a37b40 check8a37b41)))


end Erdos23.N5.Tower.Data
