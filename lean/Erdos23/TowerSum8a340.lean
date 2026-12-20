import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a340b340 : Region (allAt 256 finalTest) 340 341 := by
  apply region_ok
  decide +kernel

theorem check8a340b341 : Region (allAt 256 finalTest) 341 342 := by
  apply region_ok
  decide +kernel

theorem check8a340b342 : Region (allAt 256 finalTest) 342 343 := by
  apply region_ok
  decide +kernel

theorem check8a340b343 : Region (allAt 256 finalTest) 343 344 := by
  apply region_ok
  decide +kernel

theorem check8a340b344 : Region (allAt 256 finalTest) 344 345 := by
  apply region_ok
  decide +kernel

theorem check8a340b345 : Region (allAt 256 finalTest) 345 346 := by
  apply region_ok
  decide +kernel

theorem check8a340b346 : Region (allAt 256 finalTest) 346 347 := by
  apply region_ok
  decide +kernel

theorem check8a340b347 : Region (allAt 256 finalTest) 347 348 := by
  apply region_ok
  decide +kernel

theorem check8a340b348 : Region (allAt 256 finalTest) 348 349 := by
  apply region_ok
  decide +kernel

theorem check8a340b349 : Region (allAt 256 finalTest) 349 350 := by
  apply region_ok
  decide +kernel

theorem check8a340b350 : Region (allAt 256 finalTest) 350 351 := by
  apply region_ok
  decide +kernel

theorem check8a340b351 : Region (allAt 256 finalTest) 351 352 := by
  apply region_ok
  decide +kernel

theorem check8a340 : Region (allAt 256 finalTest) 340 352 :=
  (region_join (region_join (region_join check8a340b340 (region_join check8a340b341 check8a340b342)) (region_join check8a340b343 (region_join check8a340b344 check8a340b345))) (region_join (region_join check8a340b346 (region_join check8a340b347 check8a340b348)) (region_join check8a340b349 (region_join check8a340b350 check8a340b351))))


end Erdos23.N5.Tower.Data
