import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a25b25 : Region (allAt 256 finalTest) 25 26 := by
  apply region_ok
  decide +kernel

theorem check8a25b26 : Region (allAt 256 finalTest) 26 27 := by
  apply region_ok
  decide +kernel

theorem check8a25b27 : Region (allAt 256 finalTest) 27 28 := by
  apply region_ok
  decide +kernel

theorem check8a25b28 : Region (allAt 256 finalTest) 28 29 := by
  apply region_ok
  decide +kernel

theorem check8a25b29 : Region (allAt 256 finalTest) 29 30 := by
  apply region_ok
  decide +kernel

theorem check8a25 : Region (allAt 256 finalTest) 25 30 :=
  (region_join (region_join check8a25b25 check8a25b26) (region_join check8a25b27 (region_join check8a25b28 check8a25b29)))


end Erdos23.N5.Tower.Data
