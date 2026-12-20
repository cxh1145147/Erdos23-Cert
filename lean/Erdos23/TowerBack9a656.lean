import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a656b656 : Region (r9.backward) 656 662 := by
  apply region_ok
  decide +kernel

theorem back9a656b662 : Region (r9.backward) 662 668 := by
  apply region_ok
  decide +kernel

theorem back9a656b668 : Region (r9.backward) 668 675 := by
  apply region_ok
  decide +kernel

theorem back9a656b675 : Region (r9.backward) 675 681 := by
  apply region_ok
  decide +kernel

theorem back9a656b681 : Region (r9.backward) 681 687 := by
  apply region_ok
  decide +kernel

theorem back9a656b687 : Region (r9.backward) 687 694 := by
  apply region_ok
  decide +kernel

theorem back9a656b694 : Region (r9.backward) 694 701 := by
  apply region_ok
  decide +kernel

theorem back9a656b701 : Region (r9.backward) 701 707 := by
  apply region_ok
  decide +kernel

theorem back9a656b707 : Region (r9.backward) 707 715 := by
  apply region_ok
  decide +kernel

theorem back9a656b715 : Region (r9.backward) 715 725 := by
  apply region_ok
  decide +kernel

theorem back9a656b725 : Region (r9.backward) 725 728 := by
  apply region_ok
  decide +kernel

theorem back9a656 : Region (r9.backward) 656 728 :=
  (region_join (region_join (region_join back9a656b656 back9a656b662) (region_join back9a656b668 (region_join back9a656b675 back9a656b681))) (region_join (region_join back9a656b687 (region_join back9a656b694 back9a656b701)) (region_join back9a656b707 (region_join back9a656b715 back9a656b725))))


end Erdos23.N5.Tower.Data
