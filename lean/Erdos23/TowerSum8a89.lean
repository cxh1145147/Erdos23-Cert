import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a89b89 : Region (allAt 256 finalTest) 89 90 := by
  apply region_ok
  decide +kernel

theorem check8a89b90 : Region (allAt 256 finalTest) 90 91 := by
  apply region_ok
  decide +kernel

theorem check8a89b91 : Region (allAt 256 finalTest) 91 92 := by
  apply region_ok
  decide +kernel

theorem check8a89b92 : Region (allAt 256 finalTest) 92 93 := by
  apply region_ok
  decide +kernel

theorem check8a89b93 : Region (allAt 256 finalTest) 93 94 := by
  apply region_ok
  decide +kernel

theorem check8a89b94 : Region (allAt 256 finalTest) 94 95 := by
  apply region_ok
  decide +kernel

theorem check8a89b95 : Region (allAt 256 finalTest) 95 96 := by
  apply region_ok
  decide +kernel

theorem check8a89b96 : Region (allAt 256 finalTest) 96 97 := by
  apply region_ok
  decide +kernel

theorem check8a89 : Region (allAt 256 finalTest) 89 97 :=
  (region_join (region_join (region_join check8a89b89 check8a89b90) (region_join check8a89b91 check8a89b92)) (region_join (region_join check8a89b93 check8a89b94) (region_join check8a89b95 check8a89b96)))


end Erdos23.N5.Tower.Data
