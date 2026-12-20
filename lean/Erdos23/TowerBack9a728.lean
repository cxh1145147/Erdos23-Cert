import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a728b728 : Region (r9.backward) 728 737 := by
  apply region_ok
  decide +kernel

theorem back9a728b737 : Region (r9.backward) 737 746 := by
  apply region_ok
  decide +kernel

theorem back9a728b746 : Region (r9.backward) 746 756 := by
  apply region_ok
  decide +kernel

theorem back9a728b756 : Region (r9.backward) 756 763 := by
  apply region_ok
  decide +kernel

theorem back9a728b763 : Region (r9.backward) 763 770 := by
  apply region_ok
  decide +kernel

theorem back9a728b770 : Region (r9.backward) 770 777 := by
  apply region_ok
  decide +kernel

theorem back9a728b777 : Region (r9.backward) 777 785 := by
  apply region_ok
  decide +kernel

theorem back9a728b785 : Region (r9.backward) 785 788 := by
  apply region_ok
  decide +kernel

theorem back9a728b788 : Region (r9.backward) 788 793 := by
  apply region_ok
  decide +kernel

theorem back9a728b793 : Region (r9.backward) 793 798 := by
  apply region_ok
  decide +kernel

theorem back9a728b798 : Region (r9.backward) 798 802 := by
  apply region_ok
  decide +kernel

theorem back9a728 : Region (r9.backward) 728 802 :=
  (region_join (region_join (region_join back9a728b728 back9a728b737) (region_join back9a728b746 (region_join back9a728b756 back9a728b763))) (region_join (region_join back9a728b770 (region_join back9a728b777 back9a728b785)) (region_join back9a728b788 (region_join back9a728b793 back9a728b798))))


end Erdos23.N5.Tower.Data
