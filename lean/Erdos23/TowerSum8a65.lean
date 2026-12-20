import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a65b65 : Region (allAt 256 finalTest) 65 66 := by
  apply region_ok
  decide +kernel

theorem check8a65b66 : Region (allAt 256 finalTest) 66 67 := by
  apply region_ok
  decide +kernel

theorem check8a65b67 : Region (allAt 256 finalTest) 67 68 := by
  apply region_ok
  decide +kernel

theorem check8a65b68 : Region (allAt 256 finalTest) 68 69 := by
  apply region_ok
  decide +kernel

theorem check8a65b69 : Region (allAt 256 finalTest) 69 70 := by
  apply region_ok
  decide +kernel

theorem check8a65 : Region (allAt 256 finalTest) 65 70 :=
  (region_join (region_join check8a65b65 check8a65b66) (region_join check8a65b67 (region_join check8a65b68 check8a65b69)))


end Erdos23.N5.Tower.Data
