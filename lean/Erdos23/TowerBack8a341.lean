import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back8a341b341 : Region (r8.backward) 341 349 := by
  apply region_ok
  decide +kernel

theorem back8a341b349 : Region (r8.backward) 349 357 := by
  apply region_ok
  decide +kernel

theorem back8a341b357 : Region (r8.backward) 357 375 := by
  apply region_ok
  decide +kernel

theorem back8a341b375 : Region (r8.backward) 375 387 := by
  apply region_ok
  decide +kernel

theorem back8a341b387 : Region (r8.backward) 387 399 := by
  apply region_ok
  decide +kernel

theorem back8a341b399 : Region (r8.backward) 399 410 := by
  apply region_ok
  decide +kernel

theorem back8a341 : Region (r8.backward) 341 410 :=
  (region_join (region_join back8a341b341 (region_join back8a341b349 back8a341b357)) (region_join back8a341b375 (region_join back8a341b387 back8a341b399)))


end Erdos23.N5.Tower.Data
