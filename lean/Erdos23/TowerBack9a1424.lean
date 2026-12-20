import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1424b1424 : Region (r9.backward) 1424 1430 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1430 : Region (r9.backward) 1430 1438 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1438 : Region (r9.backward) 1438 1443 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1443 : Region (r9.backward) 1443 1449 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1449 : Region (r9.backward) 1449 1455 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1455 : Region (r9.backward) 1455 1462 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1462 : Region (r9.backward) 1462 1472 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1472 : Region (r9.backward) 1472 1480 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1480 : Region (r9.backward) 1480 1488 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1488 : Region (r9.backward) 1488 1497 := by
  apply region_ok
  decide +kernel

theorem back9a1424b1497 : Region (r9.backward) 1497 1500 := by
  apply region_ok
  decide +kernel

theorem back9a1424 : Region (r9.backward) 1424 1500 :=
  (region_join (region_join (region_join back9a1424b1424 back9a1424b1430) (region_join back9a1424b1438 (region_join back9a1424b1443 back9a1424b1449))) (region_join (region_join back9a1424b1455 (region_join back9a1424b1462 back9a1424b1472)) (region_join back9a1424b1480 (region_join back9a1424b1488 back9a1424b1497))))


end Erdos23.N5.Tower.Data
