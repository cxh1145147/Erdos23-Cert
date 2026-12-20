import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a228b228 : Region (allAt 256 finalTest) 228 229 := by
  apply region_ok
  decide +kernel

theorem check8a228b229 : Region (allAt 256 finalTest) 229 230 := by
  apply region_ok
  decide +kernel

theorem check8a228b230 : Region (allAt 256 finalTest) 230 231 := by
  apply region_ok
  decide +kernel

theorem check8a228b231 : Region (allAt 256 finalTest) 231 232 := by
  apply region_ok
  decide +kernel

theorem check8a228b232 : Region (allAt 256 finalTest) 232 233 := by
  apply region_ok
  decide +kernel

theorem check8a228b233 : Region (allAt 256 finalTest) 233 234 := by
  apply region_ok
  decide +kernel

theorem check8a228b234 : Region (allAt 256 finalTest) 234 235 := by
  apply region_ok
  decide +kernel

theorem check8a228b235 : Region (allAt 256 finalTest) 235 236 := by
  apply region_ok
  decide +kernel

theorem check8a228b236 : Region (allAt 256 finalTest) 236 237 := by
  apply region_ok
  decide +kernel

theorem check8a228b237 : Region (allAt 256 finalTest) 237 238 := by
  apply region_ok
  decide +kernel

theorem check8a228b238 : Region (allAt 256 finalTest) 238 239 := by
  apply region_ok
  decide +kernel

theorem check8a228 : Region (allAt 256 finalTest) 228 239 :=
  (region_join (region_join (region_join check8a228b228 check8a228b229) (region_join check8a228b230 (region_join check8a228b231 check8a228b232))) (region_join (region_join check8a228b233 (region_join check8a228b234 check8a228b235)) (region_join check8a228b236 (region_join check8a228b237 check8a228b238))))


end Erdos23.N5.Tower.Data
