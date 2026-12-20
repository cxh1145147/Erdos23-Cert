import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a239b239 : Region (allAt 256 finalTest) 239 240 := by
  apply region_ok
  decide +kernel

theorem check8a239b240 : Region (allAt 256 finalTest) 240 241 := by
  apply region_ok
  decide +kernel

theorem check8a239b241 : Region (allAt 256 finalTest) 241 242 := by
  apply region_ok
  decide +kernel

theorem check8a239b242 : Region (allAt 256 finalTest) 242 243 := by
  apply region_ok
  decide +kernel

theorem check8a239b243 : Region (allAt 256 finalTest) 243 244 := by
  apply region_ok
  decide +kernel

theorem check8a239b244 : Region (allAt 256 finalTest) 244 245 := by
  apply region_ok
  decide +kernel

theorem check8a239b245 : Region (allAt 256 finalTest) 245 246 := by
  apply region_ok
  decide +kernel

theorem check8a239b246 : Region (allAt 256 finalTest) 246 247 := by
  apply region_ok
  decide +kernel

theorem check8a239 : Region (allAt 256 finalTest) 239 247 :=
  (region_join (region_join (region_join check8a239b239 check8a239b240) (region_join check8a239b241 check8a239b242)) (region_join (region_join check8a239b243 check8a239b244) (region_join check8a239b245 check8a239b246)))


end Erdos23.N5.Tower.Data
