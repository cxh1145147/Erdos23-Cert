import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a280b280 : Region (allAt 256 finalTest) 280 281 := by
  apply region_ok
  decide +kernel

theorem check8a280b281 : Region (allAt 256 finalTest) 281 282 := by
  apply region_ok
  decide +kernel

theorem check8a280b282 : Region (allAt 256 finalTest) 282 283 := by
  apply region_ok
  decide +kernel

theorem check8a280b283 : Region (allAt 256 finalTest) 283 284 := by
  apply region_ok
  decide +kernel

theorem check8a280b284 : Region (allAt 256 finalTest) 284 285 := by
  apply region_ok
  decide +kernel

theorem check8a280b285 : Region (allAt 256 finalTest) 285 286 := by
  apply region_ok
  decide +kernel

theorem check8a280b286 : Region (allAt 256 finalTest) 286 287 := by
  apply region_ok
  decide +kernel

theorem check8a280b287 : Region (allAt 256 finalTest) 287 288 := by
  apply region_ok
  decide +kernel

theorem check8a280b288 : Region (allAt 256 finalTest) 288 289 := by
  apply region_ok
  decide +kernel

theorem check8a280b289 : Region (allAt 256 finalTest) 289 290 := by
  apply region_ok
  decide +kernel

theorem check8a280 : Region (allAt 256 finalTest) 280 290 :=
  (region_join (region_join (region_join check8a280b280 check8a280b281) (region_join check8a280b282 (region_join check8a280b283 check8a280b284))) (region_join (region_join check8a280b285 check8a280b286) (region_join check8a280b287 (region_join check8a280b288 check8a280b289))))


end Erdos23.N5.Tower.Data
