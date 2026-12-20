import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a59b59 : Region (allAt 256 finalTest) 59 60 := by
  apply region_ok
  decide +kernel

theorem check8a59b60 : Region (allAt 256 finalTest) 60 61 := by
  apply region_ok
  decide +kernel

theorem check8a59b61 : Region (allAt 256 finalTest) 61 62 := by
  apply region_ok
  decide +kernel

theorem check8a59b62 : Region (allAt 256 finalTest) 62 63 := by
  apply region_ok
  decide +kernel

theorem check8a59b63 : Region (allAt 256 finalTest) 63 64 := by
  apply region_ok
  decide +kernel

theorem check8a59b64 : Region (allAt 256 finalTest) 64 65 := by
  apply region_ok
  decide +kernel

theorem check8a59 : Region (allAt 256 finalTest) 59 65 :=
  (region_join (region_join check8a59b59 (region_join check8a59b60 check8a59b61)) (region_join check8a59b62 (region_join check8a59b63 check8a59b64)))


end Erdos23.N5.Tower.Data
