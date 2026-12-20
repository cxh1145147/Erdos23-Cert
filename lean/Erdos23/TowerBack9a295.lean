import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a295b295 : Region (r9.backward) 295 300 := by
  apply region_ok
  decide +kernel

theorem back9a295b300 : Region (r9.backward) 300 307 := by
  apply region_ok
  decide +kernel

theorem back9a295b307 : Region (r9.backward) 307 314 := by
  apply region_ok
  decide +kernel

theorem back9a295b314 : Region (r9.backward) 314 321 := by
  apply region_ok
  decide +kernel

theorem back9a295b321 : Region (r9.backward) 321 329 := by
  apply region_ok
  decide +kernel

theorem back9a295b329 : Region (r9.backward) 329 337 := by
  apply region_ok
  decide +kernel

theorem back9a295b337 : Region (r9.backward) 337 343 := by
  apply region_ok
  decide +kernel

theorem back9a295b343 : Region (r9.backward) 343 349 := by
  apply region_ok
  decide +kernel

theorem back9a295b349 : Region (r9.backward) 349 356 := by
  apply region_ok
  decide +kernel

theorem back9a295b356 : Region (r9.backward) 356 366 := by
  apply region_ok
  decide +kernel

theorem back9a295b366 : Region (r9.backward) 366 370 := by
  apply region_ok
  decide +kernel

theorem back9a295 : Region (r9.backward) 295 370 :=
  (region_join (region_join (region_join back9a295b295 back9a295b300) (region_join back9a295b307 (region_join back9a295b314 back9a295b321))) (region_join (region_join back9a295b329 (region_join back9a295b337 back9a295b343)) (region_join back9a295b349 (region_join back9a295b356 back9a295b366))))


end Erdos23.N5.Tower.Data
