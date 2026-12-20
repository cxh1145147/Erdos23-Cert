import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a229b229 : Region (r9.backward) 229 234 := by
  apply region_ok
  decide +kernel

theorem back9a229b234 : Region (r9.backward) 234 240 := by
  apply region_ok
  decide +kernel

theorem back9a229b240 : Region (r9.backward) 240 246 := by
  apply region_ok
  decide +kernel

theorem back9a229b246 : Region (r9.backward) 246 253 := by
  apply region_ok
  decide +kernel

theorem back9a229b253 : Region (r9.backward) 253 260 := by
  apply region_ok
  decide +kernel

theorem back9a229b260 : Region (r9.backward) 260 267 := by
  apply region_ok
  decide +kernel

theorem back9a229b267 : Region (r9.backward) 267 275 := by
  apply region_ok
  decide +kernel

theorem back9a229b275 : Region (r9.backward) 275 281 := by
  apply region_ok
  decide +kernel

theorem back9a229b281 : Region (r9.backward) 281 287 := by
  apply region_ok
  decide +kernel

theorem back9a229b287 : Region (r9.backward) 287 292 := by
  apply region_ok
  decide +kernel

theorem back9a229b292 : Region (r9.backward) 292 295 := by
  apply region_ok
  decide +kernel

theorem back9a229 : Region (r9.backward) 229 295 :=
  (region_join (region_join (region_join back9a229b229 back9a229b234) (region_join back9a229b240 (region_join back9a229b246 back9a229b253))) (region_join (region_join back9a229b260 (region_join back9a229b267 back9a229b275)) (region_join back9a229b281 (region_join back9a229b287 back9a229b292))))


end Erdos23.N5.Tower.Data
