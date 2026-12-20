import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a78b78 : Region (allAt 256 finalTest) 78 79 := by
  apply region_ok
  decide +kernel

theorem check8a78b79 : Region (allAt 256 finalTest) 79 80 := by
  apply region_ok
  decide +kernel

theorem check8a78b80 : Region (allAt 256 finalTest) 80 81 := by
  apply region_ok
  decide +kernel

theorem check8a78b81 : Region (allAt 256 finalTest) 81 82 := by
  apply region_ok
  decide +kernel

theorem check8a78 : Region (allAt 256 finalTest) 78 82 :=
  (region_join (region_join check8a78b78 check8a78b79) (region_join check8a78b80 check8a78b81))


end Erdos23.N5.Tower.Data
