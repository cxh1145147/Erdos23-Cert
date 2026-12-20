import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a11b11 : Region (allAt 256 finalTest) 11 12 := by
  apply region_ok
  decide +kernel

theorem check8a11b12 : Region (allAt 256 finalTest) 12 13 := by
  apply region_ok
  decide +kernel

theorem check8a11 : Region (allAt 256 finalTest) 11 13 :=
  (region_join check8a11b11 check8a11b12)


end Erdos23.N5.Tower.Data
