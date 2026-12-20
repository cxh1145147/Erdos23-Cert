import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a302b302 : Region (allAt 256 finalTest) 302 303 := by
  apply region_ok
  decide +kernel

theorem check8a302b303 : Region (allAt 256 finalTest) 303 304 := by
  apply region_ok
  decide +kernel

theorem check8a302b304 : Region (allAt 256 finalTest) 304 305 := by
  apply region_ok
  decide +kernel

theorem check8a302b305 : Region (allAt 256 finalTest) 305 306 := by
  apply region_ok
  decide +kernel

theorem check8a302b306 : Region (allAt 256 finalTest) 306 307 := by
  apply region_ok
  decide +kernel

theorem check8a302b307 : Region (allAt 256 finalTest) 307 308 := by
  apply region_ok
  decide +kernel

theorem check8a302b308 : Region (allAt 256 finalTest) 308 309 := by
  apply region_ok
  decide +kernel

theorem check8a302b309 : Region (allAt 256 finalTest) 309 310 := by
  apply region_ok
  decide +kernel

theorem check8a302b310 : Region (allAt 256 finalTest) 310 311 := by
  apply region_ok
  decide +kernel

theorem check8a302b311 : Region (allAt 256 finalTest) 311 312 := by
  apply region_ok
  decide +kernel

theorem check8a302b312 : Region (allAt 256 finalTest) 312 313 := by
  apply region_ok
  decide +kernel

theorem check8a302b313 : Region (allAt 256 finalTest) 313 314 := by
  apply region_ok
  decide +kernel

theorem check8a302b314 : Region (allAt 256 finalTest) 314 315 := by
  apply region_ok
  decide +kernel

theorem check8a302 : Region (allAt 256 finalTest) 302 315 :=
  (region_join (region_join (region_join check8a302b302 (region_join check8a302b303 check8a302b304)) (region_join check8a302b305 (region_join check8a302b306 check8a302b307))) (region_join (region_join check8a302b308 (region_join check8a302b309 check8a302b310)) (region_join (region_join check8a302b311 check8a302b312) (region_join check8a302b313 check8a302b314))))


end Erdos23.N5.Tower.Data
