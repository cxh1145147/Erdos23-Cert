import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a176b176 : Region (allAt 256 finalTest) 176 177 := by
  apply region_ok
  decide +kernel

theorem check8a176b177 : Region (allAt 256 finalTest) 177 178 := by
  apply region_ok
  decide +kernel

theorem check8a176b178 : Region (allAt 256 finalTest) 178 179 := by
  apply region_ok
  decide +kernel

theorem check8a176b179 : Region (allAt 256 finalTest) 179 180 := by
  apply region_ok
  decide +kernel

theorem check8a176b180 : Region (allAt 256 finalTest) 180 181 := by
  apply region_ok
  decide +kernel

theorem check8a176b181 : Region (allAt 256 finalTest) 181 182 := by
  apply region_ok
  decide +kernel

theorem check8a176b182 : Region (allAt 256 finalTest) 182 183 := by
  apply region_ok
  decide +kernel

theorem check8a176b183 : Region (allAt 256 finalTest) 183 184 := by
  apply region_ok
  decide +kernel

theorem check8a176b184 : Region (allAt 256 finalTest) 184 185 := by
  apply region_ok
  decide +kernel

theorem check8a176b185 : Region (allAt 256 finalTest) 185 186 := by
  apply region_ok
  decide +kernel

theorem check8a176 : Region (allAt 256 finalTest) 176 186 :=
  (region_join (region_join (region_join check8a176b176 check8a176b177) (region_join check8a176b178 (region_join check8a176b179 check8a176b180))) (region_join (region_join check8a176b181 check8a176b182) (region_join check8a176b183 (region_join check8a176b184 check8a176b185))))


end Erdos23.N5.Tower.Data
