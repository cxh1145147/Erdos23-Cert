import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a270b270 : Region (allAt 256 finalTest) 270 271 := by
  apply region_ok
  decide +kernel

theorem check8a270b271 : Region (allAt 256 finalTest) 271 272 := by
  apply region_ok
  decide +kernel

theorem check8a270b272 : Region (allAt 256 finalTest) 272 273 := by
  apply region_ok
  decide +kernel

theorem check8a270b273 : Region (allAt 256 finalTest) 273 274 := by
  apply region_ok
  decide +kernel

theorem check8a270b274 : Region (allAt 256 finalTest) 274 275 := by
  apply region_ok
  decide +kernel

theorem check8a270b275 : Region (allAt 256 finalTest) 275 276 := by
  apply region_ok
  decide +kernel

theorem check8a270b276 : Region (allAt 256 finalTest) 276 277 := by
  apply region_ok
  decide +kernel

theorem check8a270b277 : Region (allAt 256 finalTest) 277 278 := by
  apply region_ok
  decide +kernel

theorem check8a270b278 : Region (allAt 256 finalTest) 278 279 := by
  apply region_ok
  decide +kernel

theorem check8a270b279 : Region (allAt 256 finalTest) 279 280 := by
  apply region_ok
  decide +kernel

theorem check8a270 : Region (allAt 256 finalTest) 270 280 :=
  (region_join (region_join (region_join check8a270b270 check8a270b271) (region_join check8a270b272 (region_join check8a270b273 check8a270b274))) (region_join (region_join check8a270b275 check8a270b276) (region_join check8a270b277 (region_join check8a270b278 check8a270b279))))


end Erdos23.N5.Tower.Data
