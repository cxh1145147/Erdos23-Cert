import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a115b115 : Region (allAt 256 finalTest) 115 116 := by
  apply region_ok
  decide +kernel

theorem check8a115b116 : Region (allAt 256 finalTest) 116 117 := by
  apply region_ok
  decide +kernel

theorem check8a115b117 : Region (allAt 256 finalTest) 117 118 := by
  apply region_ok
  decide +kernel

theorem check8a115b118 : Region (allAt 256 finalTest) 118 119 := by
  apply region_ok
  decide +kernel

theorem check8a115b119 : Region (allAt 256 finalTest) 119 120 := by
  apply region_ok
  decide +kernel

theorem check8a115b120 : Region (allAt 256 finalTest) 120 121 := by
  apply region_ok
  decide +kernel

theorem check8a115b121 : Region (allAt 256 finalTest) 121 122 := by
  apply region_ok
  decide +kernel

theorem check8a115b122 : Region (allAt 256 finalTest) 122 123 := by
  apply region_ok
  decide +kernel

theorem check8a115b123 : Region (allAt 256 finalTest) 123 124 := by
  apply region_ok
  decide +kernel

theorem check8a115b124 : Region (allAt 256 finalTest) 124 125 := by
  apply region_ok
  decide +kernel

theorem check8a115b125 : Region (allAt 256 finalTest) 125 126 := by
  apply region_ok
  decide +kernel

theorem check8a115 : Region (allAt 256 finalTest) 115 126 :=
  (region_join (region_join (region_join check8a115b115 check8a115b116) (region_join check8a115b117 (region_join check8a115b118 check8a115b119))) (region_join (region_join check8a115b120 (region_join check8a115b121 check8a115b122)) (region_join check8a115b123 (region_join check8a115b124 check8a115b125))))


end Erdos23.N5.Tower.Data
