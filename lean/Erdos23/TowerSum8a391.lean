import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a391b391 : Region (allAt 256 finalTest) 391 392 := by
  apply region_ok
  decide +kernel

theorem check8a391b392 : Region (allAt 256 finalTest) 392 393 := by
  apply region_ok
  decide +kernel

theorem check8a391b393 : Region (allAt 256 finalTest) 393 394 := by
  apply region_ok
  decide +kernel

theorem check8a391b394 : Region (allAt 256 finalTest) 394 395 := by
  apply region_ok
  decide +kernel

theorem check8a391b395 : Region (allAt 256 finalTest) 395 396 := by
  apply region_ok
  decide +kernel

theorem check8a391b396 : Region (allAt 256 finalTest) 396 397 := by
  apply region_ok
  decide +kernel

theorem check8a391b397 : Region (allAt 256 finalTest) 397 398 := by
  apply region_ok
  decide +kernel

theorem check8a391b398 : Region (allAt 256 finalTest) 398 399 := by
  apply region_ok
  decide +kernel

theorem check8a391b399 : Region (allAt 256 finalTest) 399 400 := by
  apply region_ok
  decide +kernel

theorem check8a391b400 : Region (allAt 256 finalTest) 400 401 := by
  apply region_ok
  decide +kernel

theorem check8a391b401 : Region (allAt 256 finalTest) 401 402 := by
  apply region_ok
  decide +kernel

theorem check8a391b402 : Region (allAt 256 finalTest) 402 403 := by
  apply region_ok
  decide +kernel

theorem check8a391b403 : Region (allAt 256 finalTest) 403 404 := by
  apply region_ok
  decide +kernel

theorem check8a391b404 : Region (allAt 256 finalTest) 404 405 := by
  apply region_ok
  decide +kernel

theorem check8a391b405 : Region (allAt 256 finalTest) 405 406 := by
  apply region_ok
  decide +kernel

theorem check8a391b406 : Region (allAt 256 finalTest) 406 407 := by
  apply region_ok
  decide +kernel

theorem check8a391b407 : Region (allAt 256 finalTest) 407 408 := by
  apply region_ok
  decide +kernel

theorem check8a391b408 : Region (allAt 256 finalTest) 408 409 := by
  apply region_ok
  decide +kernel

theorem check8a391b409 : Region (allAt 256 finalTest) 409 410 := by
  apply region_ok
  decide +kernel

theorem check8a391 : Region (allAt 256 finalTest) 391 410 :=
  (region_join (region_join (region_join (region_join check8a391b391 check8a391b392) (region_join check8a391b393 check8a391b394)) (region_join (region_join check8a391b395 check8a391b396) (region_join check8a391b397 (region_join check8a391b398 check8a391b399)))) (region_join (region_join (region_join check8a391b400 check8a391b401) (region_join check8a391b402 (region_join check8a391b403 check8a391b404))) (region_join (region_join check8a391b405 check8a391b406) (region_join check8a391b407 (region_join check8a391b408 check8a391b409)))))


end Erdos23.N5.Tower.Data
