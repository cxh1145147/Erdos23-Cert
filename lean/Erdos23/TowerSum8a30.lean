import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a30b30 : Region (allAt 256 finalTest) 30 31 := by
  apply region_ok
  decide +kernel

theorem check8a30b31 : Region (allAt 256 finalTest) 31 32 := by
  apply region_ok
  decide +kernel

theorem check8a30b32 : Region (allAt 256 finalTest) 32 33 := by
  apply region_ok
  decide +kernel

theorem check8a30b33 : Region (allAt 256 finalTest) 33 34 := by
  apply region_ok
  decide +kernel

theorem check8a30b34 : Region (allAt 256 finalTest) 34 35 := by
  apply region_ok
  decide +kernel

theorem check8a30b35 : Region (allAt 256 finalTest) 35 36 := by
  apply region_ok
  decide +kernel

theorem check8a30b36 : Region (allAt 256 finalTest) 36 37 := by
  apply region_ok
  decide +kernel

theorem check8a30 : Region (allAt 256 finalTest) 30 37 :=
  (region_join (region_join check8a30b30 (region_join check8a30b31 check8a30b32)) (region_join (region_join check8a30b33 check8a30b34) (region_join check8a30b35 check8a30b36)))


end Erdos23.N5.Tower.Data
