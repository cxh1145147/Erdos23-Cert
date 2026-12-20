import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1586b1586 : Region (r9.backward) 1586 1594 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1594 : Region (r9.backward) 1594 1604 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1604 : Region (r9.backward) 1604 1612 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1612 : Region (r9.backward) 1612 1620 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1620 : Region (r9.backward) 1620 1627 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1627 : Region (r9.backward) 1627 1634 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1634 : Region (r9.backward) 1634 1641 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1641 : Region (r9.backward) 1641 1646 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1646 : Region (r9.backward) 1646 1652 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1652 : Region (r9.backward) 1652 1659 := by
  apply region_ok
  decide +kernel

theorem back9a1586b1659 : Region (r9.backward) 1659 1666 := by
  apply region_ok
  decide +kernel

theorem back9a1586 : Region (r9.backward) 1586 1666 :=
  (region_join (region_join (region_join back9a1586b1586 back9a1586b1594) (region_join back9a1586b1604 (region_join back9a1586b1612 back9a1586b1620))) (region_join (region_join back9a1586b1627 (region_join back9a1586b1634 back9a1586b1641)) (region_join back9a1586b1646 (region_join back9a1586b1652 back9a1586b1659))))


end Erdos23.N5.Tower.Data
