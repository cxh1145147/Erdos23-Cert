import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a49b49 : Region (allAt 256 finalTest) 49 50 := by
  apply region_ok
  decide +kernel

theorem check8a49b50 : Region (allAt 256 finalTest) 50 51 := by
  apply region_ok
  decide +kernel

theorem check8a49b51 : Region (allAt 256 finalTest) 51 52 := by
  apply region_ok
  decide +kernel

theorem check8a49b52 : Region (allAt 256 finalTest) 52 53 := by
  apply region_ok
  decide +kernel

theorem check8a49b53 : Region (allAt 256 finalTest) 53 54 := by
  apply region_ok
  decide +kernel

theorem check8a49b54 : Region (allAt 256 finalTest) 54 55 := by
  apply region_ok
  decide +kernel

theorem check8a49b55 : Region (allAt 256 finalTest) 55 56 := by
  apply region_ok
  decide +kernel

theorem check8a49 : Region (allAt 256 finalTest) 49 56 :=
  (region_join (region_join check8a49b49 (region_join check8a49b50 check8a49b51)) (region_join (region_join check8a49b52 check8a49b53) (region_join check8a49b54 check8a49b55)))


end Erdos23.N5.Tower.Data
