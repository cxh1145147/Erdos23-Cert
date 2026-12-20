import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back7a48b48 : Region (r7.backward) 48 49 := by
  apply region_ok
  decide +kernel

theorem back7a48b49 : Region (r7.backward) 49 50 := by
  apply region_ok
  decide +kernel

theorem back7a48b50 : Region (r7.backward) 50 52 := by
  apply region_ok
  decide +kernel

theorem back7a48b52 : Region (r7.backward) 52 53 := by
  apply region_ok
  decide +kernel

theorem back7a48b53 : Region (r7.backward) 53 54 := by
  apply region_ok
  decide +kernel

theorem back7a48 : Region (r7.backward) 48 54 :=
  (region_join (region_join back7a48b48 back7a48b49) (region_join back7a48b50 (region_join back7a48b52 back7a48b53)))


end Erdos23.N5.Tower.Data
