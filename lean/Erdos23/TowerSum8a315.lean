import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a315b315 : Region (allAt 256 finalTest) 315 316 := by
  apply region_ok
  decide +kernel

theorem check8a315b316 : Region (allAt 256 finalTest) 316 317 := by
  apply region_ok
  decide +kernel

theorem check8a315b317 : Region (allAt 256 finalTest) 317 318 := by
  apply region_ok
  decide +kernel

theorem check8a315b318 : Region (allAt 256 finalTest) 318 319 := by
  apply region_ok
  decide +kernel

theorem check8a315b319 : Region (allAt 256 finalTest) 319 320 := by
  apply region_ok
  decide +kernel

theorem check8a315b320 : Region (allAt 256 finalTest) 320 321 := by
  apply region_ok
  decide +kernel

theorem check8a315b321 : Region (allAt 256 finalTest) 321 322 := by
  apply region_ok
  decide +kernel

theorem check8a315b322 : Region (allAt 256 finalTest) 322 323 := by
  apply region_ok
  decide +kernel

theorem check8a315b323 : Region (allAt 256 finalTest) 323 324 := by
  apply region_ok
  decide +kernel

theorem check8a315b324 : Region (allAt 256 finalTest) 324 325 := by
  apply region_ok
  decide +kernel

theorem check8a315b325 : Region (allAt 256 finalTest) 325 326 := by
  apply region_ok
  decide +kernel

theorem check8a315 : Region (allAt 256 finalTest) 315 326 :=
  (region_join (region_join (region_join check8a315b315 check8a315b316) (region_join check8a315b317 (region_join check8a315b318 check8a315b319))) (region_join (region_join check8a315b320 (region_join check8a315b321 check8a315b322)) (region_join check8a315b323 (region_join check8a315b324 check8a315b325))))


end Erdos23.N5.Tower.Data
