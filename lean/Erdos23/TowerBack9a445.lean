import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a445b445 : Region (r9.backward) 445 454 := by
  apply region_ok
  decide +kernel

theorem back9a445b454 : Region (r9.backward) 454 463 := by
  apply region_ok
  decide +kernel

theorem back9a445b463 : Region (r9.backward) 463 471 := by
  apply region_ok
  decide +kernel

theorem back9a445b471 : Region (r9.backward) 471 479 := by
  apply region_ok
  decide +kernel

theorem back9a445b479 : Region (r9.backward) 479 487 := by
  apply region_ok
  decide +kernel

theorem back9a445b487 : Region (r9.backward) 487 493 := by
  apply region_ok
  decide +kernel

theorem back9a445b493 : Region (r9.backward) 493 499 := by
  apply region_ok
  decide +kernel

theorem back9a445b499 : Region (r9.backward) 499 503 := by
  apply region_ok
  decide +kernel

theorem back9a445b503 : Region (r9.backward) 503 508 := by
  apply region_ok
  decide +kernel

theorem back9a445b508 : Region (r9.backward) 508 513 := by
  apply region_ok
  decide +kernel

theorem back9a445b513 : Region (r9.backward) 513 519 := by
  apply region_ok
  decide +kernel

theorem back9a445b519 : Region (r9.backward) 519 520 := by
  apply region_ok
  decide +kernel

theorem back9a445 : Region (r9.backward) 445 520 :=
  (region_join (region_join (region_join back9a445b445 (region_join back9a445b454 back9a445b463)) (region_join back9a445b471 (region_join back9a445b479 back9a445b487))) (region_join (region_join back9a445b493 (region_join back9a445b499 back9a445b503)) (region_join back9a445b508 (region_join back9a445b513 back9a445b519))))


end Erdos23.N5.Tower.Data
