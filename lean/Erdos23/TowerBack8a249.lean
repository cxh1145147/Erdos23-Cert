import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back8a249b249 : Region (r8.backward) 249 258 := by
  apply region_ok
  decide +kernel

theorem back8a249b258 : Region (r8.backward) 258 269 := by
  apply region_ok
  decide +kernel

theorem back8a249b269 : Region (r8.backward) 269 276 := by
  apply region_ok
  decide +kernel

theorem back8a249b276 : Region (r8.backward) 276 284 := by
  apply region_ok
  decide +kernel

theorem back8a249b284 : Region (r8.backward) 284 292 := by
  apply region_ok
  decide +kernel

theorem back8a249b292 : Region (r8.backward) 292 300 := by
  apply region_ok
  decide +kernel

theorem back8a249b300 : Region (r8.backward) 300 307 := by
  apply region_ok
  decide +kernel

theorem back8a249b307 : Region (r8.backward) 307 317 := by
  apply region_ok
  decide +kernel

theorem back8a249b317 : Region (r8.backward) 317 325 := by
  apply region_ok
  decide +kernel

theorem back8a249b325 : Region (r8.backward) 325 332 := by
  apply region_ok
  decide +kernel

theorem back8a249b332 : Region (r8.backward) 332 341 := by
  apply region_ok
  decide +kernel

theorem back8a249 : Region (r8.backward) 249 341 :=
  (region_join (region_join (region_join back8a249b249 back8a249b258) (region_join back8a249b269 (region_join back8a249b276 back8a249b284))) (region_join (region_join back8a249b292 (region_join back8a249b300 back8a249b307)) (region_join back8a249b317 (region_join back8a249b325 back8a249b332))))


end Erdos23.N5.Tower.Data
