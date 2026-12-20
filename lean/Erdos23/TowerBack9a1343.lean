import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1343b1343 : Region (r9.backward) 1343 1350 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1350 : Region (r9.backward) 1350 1357 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1357 : Region (r9.backward) 1357 1365 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1365 : Region (r9.backward) 1365 1372 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1372 : Region (r9.backward) 1372 1382 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1382 : Region (r9.backward) 1382 1389 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1389 : Region (r9.backward) 1389 1398 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1398 : Region (r9.backward) 1398 1406 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1406 : Region (r9.backward) 1406 1414 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1414 : Region (r9.backward) 1414 1420 := by
  apply region_ok
  decide +kernel

theorem back9a1343b1420 : Region (r9.backward) 1420 1424 := by
  apply region_ok
  decide +kernel

theorem back9a1343 : Region (r9.backward) 1343 1424 :=
  (region_join (region_join (region_join back9a1343b1343 back9a1343b1350) (region_join back9a1343b1357 (region_join back9a1343b1365 back9a1343b1372))) (region_join (region_join back9a1343b1382 (region_join back9a1343b1389 back9a1343b1398)) (region_join back9a1343b1406 (region_join back9a1343b1414 back9a1343b1420))))


end Erdos23.N5.Tower.Data
