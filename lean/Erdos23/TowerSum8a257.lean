import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a257b257 : Region (allAt 256 finalTest) 257 258 := by
  apply region_ok
  decide +kernel

theorem check8a257b258 : Region (allAt 256 finalTest) 258 259 := by
  apply region_ok
  decide +kernel

theorem check8a257b259 : Region (allAt 256 finalTest) 259 260 := by
  apply region_ok
  decide +kernel

theorem check8a257b260 : Region (allAt 256 finalTest) 260 261 := by
  apply region_ok
  decide +kernel

theorem check8a257b261 : Region (allAt 256 finalTest) 261 262 := by
  apply region_ok
  decide +kernel

theorem check8a257b262 : Region (allAt 256 finalTest) 262 263 := by
  apply region_ok
  decide +kernel

theorem check8a257b263 : Region (allAt 256 finalTest) 263 264 := by
  apply region_ok
  decide +kernel

theorem check8a257b264 : Region (allAt 256 finalTest) 264 265 := by
  apply region_ok
  decide +kernel

theorem check8a257b265 : Region (allAt 256 finalTest) 265 266 := by
  apply region_ok
  decide +kernel

theorem check8a257b266 : Region (allAt 256 finalTest) 266 267 := by
  apply region_ok
  decide +kernel

theorem check8a257b267 : Region (allAt 256 finalTest) 267 268 := by
  apply region_ok
  decide +kernel

theorem check8a257b268 : Region (allAt 256 finalTest) 268 269 := by
  apply region_ok
  decide +kernel

theorem check8a257b269 : Region (allAt 256 finalTest) 269 270 := by
  apply region_ok
  decide +kernel

theorem check8a257 : Region (allAt 256 finalTest) 257 270 :=
  (region_join (region_join (region_join check8a257b257 (region_join check8a257b258 check8a257b259)) (region_join check8a257b260 (region_join check8a257b261 check8a257b262))) (region_join (region_join check8a257b263 (region_join check8a257b264 check8a257b265)) (region_join (region_join check8a257b266 check8a257b267) (region_join check8a257b268 check8a257b269))))


end Erdos23.N5.Tower.Data
