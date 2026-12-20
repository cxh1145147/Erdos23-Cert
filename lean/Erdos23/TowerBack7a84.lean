import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a84b84 : Region (r7.backward) 84 86 := by
  apply region_ok
  decide +kernel

theorem back7a84b86 : Region (r7.backward) 86 88 := by
  apply region_ok
  decide +kernel

theorem back7a84b88 : Region (r7.backward) 88 89 := by
  apply region_ok
  decide +kernel

theorem back7a84b89 : Region (r7.backward) 89 92 := by
  apply region_ok
  decide +kernel

theorem back7a84b92 : Region (r7.backward) 92 95 := by
  apply region_ok
  decide +kernel

theorem back7a84 : Region (r7.backward) 84 95 :=
  (region_join (region_join back7a84b84 back7a84b86) (region_join back7a84b88 (region_join back7a84b89 back7a84b92)))


end Erdos23.N5.Tower.Data
