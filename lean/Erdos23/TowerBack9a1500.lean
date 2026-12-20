import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1500b1500 : Region (r9.backward) 1500 1510 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1510 : Region (r9.backward) 1510 1521 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1521 : Region (r9.backward) 1521 1530 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1530 : Region (r9.backward) 1530 1540 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1540 : Region (r9.backward) 1540 1548 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1548 : Region (r9.backward) 1548 1557 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1557 : Region (r9.backward) 1557 1563 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1563 : Region (r9.backward) 1563 1569 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1569 : Region (r9.backward) 1569 1577 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1577 : Region (r9.backward) 1577 1583 := by
  apply region_ok
  decide +kernel

theorem back9a1500b1583 : Region (r9.backward) 1583 1586 := by
  apply region_ok
  decide +kernel

theorem back9a1500 : Region (r9.backward) 1500 1586 :=
  (region_join (region_join (region_join back9a1500b1500 back9a1500b1510) (region_join back9a1500b1521 (region_join back9a1500b1530 back9a1500b1540))) (region_join (region_join back9a1500b1548 (region_join back9a1500b1557 back9a1500b1563)) (region_join back9a1500b1569 (region_join back9a1500b1577 back9a1500b1583))))


end Erdos23.N5.Tower.Data
