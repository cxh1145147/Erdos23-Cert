import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a520b520 : Region (r9.backward) 520 526 := by
  apply region_ok
  decide +kernel

theorem back9a520b526 : Region (r9.backward) 526 531 := by
  apply region_ok
  decide +kernel

theorem back9a520b531 : Region (r9.backward) 531 536 := by
  apply region_ok
  decide +kernel

theorem back9a520b536 : Region (r9.backward) 536 544 := by
  apply region_ok
  decide +kernel

theorem back9a520b544 : Region (r9.backward) 544 549 := by
  apply region_ok
  decide +kernel

theorem back9a520b549 : Region (r9.backward) 549 554 := by
  apply region_ok
  decide +kernel

theorem back9a520b554 : Region (r9.backward) 554 561 := by
  apply region_ok
  decide +kernel

theorem back9a520b561 : Region (r9.backward) 561 567 := by
  apply region_ok
  decide +kernel

theorem back9a520b567 : Region (r9.backward) 567 573 := by
  apply region_ok
  decide +kernel

theorem back9a520b573 : Region (r9.backward) 573 581 := by
  apply region_ok
  decide +kernel

theorem back9a520b581 : Region (r9.backward) 581 591 := by
  apply region_ok
  decide +kernel

theorem back9a520 : Region (r9.backward) 520 591 :=
  (region_join (region_join (region_join back9a520b520 back9a520b526) (region_join back9a520b531 (region_join back9a520b536 back9a520b544))) (region_join (region_join back9a520b549 (region_join back9a520b554 back9a520b561)) (region_join back9a520b567 (region_join back9a520b573 back9a520b581))))


end Erdos23.N5.Tower.Data
