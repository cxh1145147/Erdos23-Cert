import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a352b352 : Region (allAt 256 finalTest) 352 353 := by
  apply region_ok
  decide +kernel

theorem check8a352b353 : Region (allAt 256 finalTest) 353 354 := by
  apply region_ok
  decide +kernel

theorem check8a352b354 : Region (allAt 256 finalTest) 354 355 := by
  apply region_ok
  decide +kernel

theorem check8a352b355 : Region (allAt 256 finalTest) 355 356 := by
  apply region_ok
  decide +kernel

theorem check8a352b356 : Region (allAt 256 finalTest) 356 357 := by
  apply region_ok
  decide +kernel

theorem check8a352b357 : Region (allAt 256 finalTest) 357 358 := by
  apply region_ok
  decide +kernel

theorem check8a352b358 : Region (allAt 256 finalTest) 358 359 := by
  apply region_ok
  decide +kernel

theorem check8a352b359 : Region (allAt 256 finalTest) 359 360 := by
  apply region_ok
  decide +kernel

theorem check8a352b360 : Region (allAt 256 finalTest) 360 361 := by
  apply region_ok
  decide +kernel

theorem check8a352b361 : Region (allAt 256 finalTest) 361 362 := by
  apply region_ok
  decide +kernel

theorem check8a352b362 : Region (allAt 256 finalTest) 362 363 := by
  apply region_ok
  decide +kernel

theorem check8a352b363 : Region (allAt 256 finalTest) 363 364 := by
  apply region_ok
  decide +kernel

theorem check8a352b364 : Region (allAt 256 finalTest) 364 365 := by
  apply region_ok
  decide +kernel

theorem check8a352b365 : Region (allAt 256 finalTest) 365 366 := by
  apply region_ok
  decide +kernel

theorem check8a352b366 : Region (allAt 256 finalTest) 366 367 := by
  apply region_ok
  decide +kernel

theorem check8a352b367 : Region (allAt 256 finalTest) 367 368 := by
  apply region_ok
  decide +kernel

theorem check8a352b368 : Region (allAt 256 finalTest) 368 369 := by
  apply region_ok
  decide +kernel

theorem check8a352b369 : Region (allAt 256 finalTest) 369 370 := by
  apply region_ok
  decide +kernel

theorem check8a352b370 : Region (allAt 256 finalTest) 370 371 := by
  apply region_ok
  decide +kernel

theorem check8a352 : Region (allAt 256 finalTest) 352 371 :=
  (region_join (region_join (region_join (region_join check8a352b352 check8a352b353) (region_join check8a352b354 check8a352b355)) (region_join (region_join check8a352b356 check8a352b357) (region_join check8a352b358 (region_join check8a352b359 check8a352b360)))) (region_join (region_join (region_join check8a352b361 check8a352b362) (region_join check8a352b363 (region_join check8a352b364 check8a352b365))) (region_join (region_join check8a352b366 check8a352b367) (region_join check8a352b368 (region_join check8a352b369 check8a352b370)))))


end Erdos23.N5.Tower.Data
