import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1747b1747 : Region (r9.backward) 1747 1753 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1753 : Region (r9.backward) 1753 1760 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1760 : Region (r9.backward) 1760 1767 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1767 : Region (r9.backward) 1767 1776 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1776 : Region (r9.backward) 1776 1782 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1782 : Region (r9.backward) 1782 1792 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1792 : Region (r9.backward) 1792 1803 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1803 : Region (r9.backward) 1803 1812 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1812 : Region (r9.backward) 1812 1819 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1819 : Region (r9.backward) 1819 1826 := by
  apply region_ok
  decide +kernel

theorem back9a1747b1826 : Region (r9.backward) 1826 1833 := by
  apply region_ok
  decide +kernel

theorem back9a1747 : Region (r9.backward) 1747 1833 :=
  (region_join (region_join (region_join back9a1747b1747 back9a1747b1753) (region_join back9a1747b1760 (region_join back9a1747b1767 back9a1747b1776))) (region_join (region_join back9a1747b1782 (region_join back9a1747b1792 back9a1747b1803)) (region_join back9a1747b1812 (region_join back9a1747b1819 back9a1747b1826))))


end Erdos23.N5.Tower.Data
