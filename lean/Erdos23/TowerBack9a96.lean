import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a96b96 : Region (r9.backward) 96 103 := by
  apply region_ok
  decide +kernel

theorem back9a96b103 : Region (r9.backward) 103 109 := by
  apply region_ok
  decide +kernel

theorem back9a96b109 : Region (r9.backward) 109 113 := by
  apply region_ok
  decide +kernel

theorem back9a96b113 : Region (r9.backward) 113 118 := by
  apply region_ok
  decide +kernel

theorem back9a96b118 : Region (r9.backward) 118 124 := by
  apply region_ok
  decide +kernel

theorem back9a96b124 : Region (r9.backward) 124 131 := by
  apply region_ok
  decide +kernel

theorem back9a96b131 : Region (r9.backward) 131 136 := by
  apply region_ok
  decide +kernel

theorem back9a96b136 : Region (r9.backward) 136 142 := by
  apply region_ok
  decide +kernel

theorem back9a96b142 : Region (r9.backward) 142 148 := by
  apply region_ok
  decide +kernel

theorem back9a96b148 : Region (r9.backward) 148 153 := by
  apply region_ok
  decide +kernel

theorem back9a96b153 : Region (r9.backward) 153 158 := by
  apply region_ok
  decide +kernel

theorem back9a96 : Region (r9.backward) 96 158 :=
  (region_join (region_join (region_join back9a96b96 back9a96b103) (region_join back9a96b109 (region_join back9a96b113 back9a96b118))) (region_join (region_join back9a96b124 (region_join back9a96b131 back9a96b136)) (region_join back9a96b142 (region_join back9a96b148 back9a96b153))))


end Erdos23.N5.Tower.Data
