import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a326b326 : Region (allAt 256 finalTest) 326 327 := by
  apply region_ok
  decide +kernel

theorem check8a326b327 : Region (allAt 256 finalTest) 327 328 := by
  apply region_ok
  decide +kernel

theorem check8a326b328 : Region (allAt 256 finalTest) 328 329 := by
  apply region_ok
  decide +kernel

theorem check8a326b329 : Region (allAt 256 finalTest) 329 330 := by
  apply region_ok
  decide +kernel

theorem check8a326b330 : Region (allAt 256 finalTest) 330 331 := by
  apply region_ok
  decide +kernel

theorem check8a326b331 : Region (allAt 256 finalTest) 331 332 := by
  apply region_ok
  decide +kernel

theorem check8a326b332 : Region (allAt 256 finalTest) 332 333 := by
  apply region_ok
  decide +kernel

theorem check8a326b333 : Region (allAt 256 finalTest) 333 334 := by
  apply region_ok
  decide +kernel

theorem check8a326b334 : Region (allAt 256 finalTest) 334 335 := by
  apply region_ok
  decide +kernel

theorem check8a326b335 : Region (allAt 256 finalTest) 335 336 := by
  apply region_ok
  decide +kernel

theorem check8a326b336 : Region (allAt 256 finalTest) 336 337 := by
  apply region_ok
  decide +kernel

theorem check8a326b337 : Region (allAt 256 finalTest) 337 338 := by
  apply region_ok
  decide +kernel

theorem check8a326b338 : Region (allAt 256 finalTest) 338 339 := by
  apply region_ok
  decide +kernel

theorem check8a326b339 : Region (allAt 256 finalTest) 339 340 := by
  apply region_ok
  decide +kernel

theorem check8a326 : Region (allAt 256 finalTest) 326 340 :=
  (region_join (region_join (region_join check8a326b326 (region_join check8a326b327 check8a326b328)) (region_join (region_join check8a326b329 check8a326b330) (region_join check8a326b331 check8a326b332))) (region_join (region_join check8a326b333 (region_join check8a326b334 check8a326b335)) (region_join (region_join check8a326b336 check8a326b337) (region_join check8a326b338 check8a326b339))))


end Erdos23.N5.Tower.Data
