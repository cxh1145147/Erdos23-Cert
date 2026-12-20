import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a320b320 : Region (r9.forward) 320 329 := by
  apply region_ok
  decide +kernel

theorem forward9a320b329 : Region (r9.forward) 329 338 := by
  apply region_ok
  decide +kernel

theorem forward9a320b338 : Region (r9.forward) 338 347 := by
  apply region_ok
  decide +kernel

theorem forward9a320b347 : Region (r9.forward) 347 356 := by
  apply region_ok
  decide +kernel

theorem forward9a320b356 : Region (r9.forward) 356 365 := by
  apply region_ok
  decide +kernel

theorem forward9a320b365 : Region (r9.forward) 365 374 := by
  apply region_ok
  decide +kernel

theorem forward9a320b374 : Region (r9.forward) 374 383 := by
  apply region_ok
  decide +kernel

theorem forward9a320b383 : Region (r9.forward) 383 392 := by
  apply region_ok
  decide +kernel

theorem forward9a320b392 : Region (r9.forward) 392 400 := by
  apply region_ok
  decide +kernel

theorem forward9a320 : Region (r9.forward) 320 400 :=
  (region_join (region_join (region_join forward9a320b320 forward9a320b329) (region_join forward9a320b338 forward9a320b347)) (region_join (region_join forward9a320b356 forward9a320b365) (region_join forward9a320b374 (region_join forward9a320b383 forward9a320b392))))


end Erdos23.N5.Tower.Data
