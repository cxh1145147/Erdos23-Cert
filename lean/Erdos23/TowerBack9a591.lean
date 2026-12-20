import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a591b591 : Region (r9.backward) 591 598 := by
  apply region_ok
  decide +kernel

theorem back9a591b598 : Region (r9.backward) 598 603 := by
  apply region_ok
  decide +kernel

theorem back9a591b603 : Region (r9.backward) 603 609 := by
  apply region_ok
  decide +kernel

theorem back9a591b609 : Region (r9.backward) 609 617 := by
  apply region_ok
  decide +kernel

theorem back9a591b617 : Region (r9.backward) 617 623 := by
  apply region_ok
  decide +kernel

theorem back9a591b623 : Region (r9.backward) 623 629 := by
  apply region_ok
  decide +kernel

theorem back9a591b629 : Region (r9.backward) 629 635 := by
  apply region_ok
  decide +kernel

theorem back9a591b635 : Region (r9.backward) 635 640 := by
  apply region_ok
  decide +kernel

theorem back9a591b640 : Region (r9.backward) 640 647 := by
  apply region_ok
  decide +kernel

theorem back9a591b647 : Region (r9.backward) 647 654 := by
  apply region_ok
  decide +kernel

theorem back9a591b654 : Region (r9.backward) 654 656 := by
  apply region_ok
  decide +kernel

theorem back9a591 : Region (r9.backward) 591 656 :=
  (region_join (region_join (region_join back9a591b591 back9a591b598) (region_join back9a591b603 (region_join back9a591b609 back9a591b617))) (region_join (region_join back9a591b623 (region_join back9a591b629 back9a591b635)) (region_join back9a591b640 (region_join back9a591b647 back9a591b654))))


end Erdos23.N5.Tower.Data
