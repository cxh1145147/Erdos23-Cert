import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1666b1666 : Region (r9.backward) 1666 1674 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1674 : Region (r9.backward) 1674 1682 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1682 : Region (r9.backward) 1682 1688 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1688 : Region (r9.backward) 1688 1695 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1695 : Region (r9.backward) 1695 1702 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1702 : Region (r9.backward) 1702 1708 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1708 : Region (r9.backward) 1708 1715 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1715 : Region (r9.backward) 1715 1725 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1725 : Region (r9.backward) 1725 1735 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1735 : Region (r9.backward) 1735 1743 := by
  apply region_ok
  decide +kernel

theorem back9a1666b1743 : Region (r9.backward) 1743 1747 := by
  apply region_ok
  decide +kernel

theorem back9a1666 : Region (r9.backward) 1666 1747 :=
  (region_join (region_join (region_join back9a1666b1666 back9a1666b1674) (region_join back9a1666b1682 (region_join back9a1666b1688 back9a1666b1695))) (region_join (region_join back9a1666b1702 (region_join back9a1666b1708 back9a1666b1715)) (region_join back9a1666b1725 (region_join back9a1666b1735 back9a1666b1743))))


end Erdos23.N5.Tower.Data
