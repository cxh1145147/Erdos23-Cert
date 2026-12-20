import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a240b240 : Region (r9.forward) 240 249 := by
  apply region_ok
  decide +kernel

theorem forward9a240b249 : Region (r9.forward) 249 258 := by
  apply region_ok
  decide +kernel

theorem forward9a240b258 : Region (r9.forward) 258 267 := by
  apply region_ok
  decide +kernel

theorem forward9a240b267 : Region (r9.forward) 267 276 := by
  apply region_ok
  decide +kernel

theorem forward9a240b276 : Region (r9.forward) 276 285 := by
  apply region_ok
  decide +kernel

theorem forward9a240b285 : Region (r9.forward) 285 294 := by
  apply region_ok
  decide +kernel

theorem forward9a240b294 : Region (r9.forward) 294 303 := by
  apply region_ok
  decide +kernel

theorem forward9a240b303 : Region (r9.forward) 303 312 := by
  apply region_ok
  decide +kernel

theorem forward9a240b312 : Region (r9.forward) 312 320 := by
  apply region_ok
  decide +kernel

theorem forward9a240 : Region (r9.forward) 240 320 :=
  (region_join (region_join (region_join forward9a240b240 forward9a240b249) (region_join forward9a240b258 forward9a240b267)) (region_join (region_join forward9a240b276 forward9a240b285) (region_join forward9a240b294 (region_join forward9a240b303 forward9a240b312))))


end Erdos23.N5.Tower.Data
