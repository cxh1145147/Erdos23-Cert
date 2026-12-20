import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a290b290 : Region (allAt 256 finalTest) 290 291 := by
  apply region_ok
  decide +kernel

theorem check8a290b291 : Region (allAt 256 finalTest) 291 292 := by
  apply region_ok
  decide +kernel

theorem check8a290b292 : Region (allAt 256 finalTest) 292 293 := by
  apply region_ok
  decide +kernel

theorem check8a290b293 : Region (allAt 256 finalTest) 293 294 := by
  apply region_ok
  decide +kernel

theorem check8a290b294 : Region (allAt 256 finalTest) 294 295 := by
  apply region_ok
  decide +kernel

theorem check8a290b295 : Region (allAt 256 finalTest) 295 296 := by
  apply region_ok
  decide +kernel

theorem check8a290b296 : Region (allAt 256 finalTest) 296 297 := by
  apply region_ok
  decide +kernel

theorem check8a290b297 : Region (allAt 256 finalTest) 297 298 := by
  apply region_ok
  decide +kernel

theorem check8a290b298 : Region (allAt 256 finalTest) 298 299 := by
  apply region_ok
  decide +kernel

theorem check8a290b299 : Region (allAt 256 finalTest) 299 300 := by
  apply region_ok
  decide +kernel

theorem check8a290b300 : Region (allAt 256 finalTest) 300 301 := by
  apply region_ok
  decide +kernel

theorem check8a290b301 : Region (allAt 256 finalTest) 301 302 := by
  apply region_ok
  decide +kernel

theorem check8a290 : Region (allAt 256 finalTest) 290 302 :=
  (region_join (region_join (region_join check8a290b290 (region_join check8a290b291 check8a290b292)) (region_join check8a290b293 (region_join check8a290b294 check8a290b295))) (region_join (region_join check8a290b296 (region_join check8a290b297 check8a290b298)) (region_join check8a290b299 (region_join check8a290b300 check8a290b301))))


end Erdos23.N5.Tower.Data
