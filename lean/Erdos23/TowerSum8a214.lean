import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a214b214 : Region (allAt 256 finalTest) 214 215 := by
  apply region_ok
  decide +kernel

theorem check8a214b215 : Region (allAt 256 finalTest) 215 216 := by
  apply region_ok
  decide +kernel

theorem check8a214b216 : Region (allAt 256 finalTest) 216 217 := by
  apply region_ok
  decide +kernel

theorem check8a214b217 : Region (allAt 256 finalTest) 217 218 := by
  apply region_ok
  decide +kernel

theorem check8a214b218 : Region (allAt 256 finalTest) 218 219 := by
  apply region_ok
  decide +kernel

theorem check8a214b219 : Region (allAt 256 finalTest) 219 220 := by
  apply region_ok
  decide +kernel

theorem check8a214b220 : Region (allAt 256 finalTest) 220 221 := by
  apply region_ok
  decide +kernel

theorem check8a214b221 : Region (allAt 256 finalTest) 221 222 := by
  apply region_ok
  decide +kernel

theorem check8a214b222 : Region (allAt 256 finalTest) 222 223 := by
  apply region_ok
  decide +kernel

theorem check8a214b223 : Region (allAt 256 finalTest) 223 224 := by
  apply region_ok
  decide +kernel

theorem check8a214b224 : Region (allAt 256 finalTest) 224 225 := by
  apply region_ok
  decide +kernel

theorem check8a214b225 : Region (allAt 256 finalTest) 225 226 := by
  apply region_ok
  decide +kernel

theorem check8a214b226 : Region (allAt 256 finalTest) 226 227 := by
  apply region_ok
  decide +kernel

theorem check8a214b227 : Region (allAt 256 finalTest) 227 228 := by
  apply region_ok
  decide +kernel

theorem check8a214 : Region (allAt 256 finalTest) 214 228 :=
  (region_join (region_join (region_join check8a214b214 (region_join check8a214b215 check8a214b216)) (region_join (region_join check8a214b217 check8a214b218) (region_join check8a214b219 check8a214b220))) (region_join (region_join check8a214b221 (region_join check8a214b222 check8a214b223)) (region_join (region_join check8a214b224 check8a214b225) (region_join check8a214b226 check8a214b227))))


end Erdos23.N5.Tower.Data
