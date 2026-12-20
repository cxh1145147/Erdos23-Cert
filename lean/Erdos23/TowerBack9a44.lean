import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a44b44 : Region (r9.backward) 44 48 := by
  apply region_ok
  decide +kernel

theorem back9a44b48 : Region (r9.backward) 48 52 := by
  apply region_ok
  decide +kernel

theorem back9a44b52 : Region (r9.backward) 52 58 := by
  apply region_ok
  decide +kernel

theorem back9a44b58 : Region (r9.backward) 58 62 := by
  apply region_ok
  decide +kernel

theorem back9a44b62 : Region (r9.backward) 62 67 := by
  apply region_ok
  decide +kernel

theorem back9a44b67 : Region (r9.backward) 67 74 := by
  apply region_ok
  decide +kernel

theorem back9a44b74 : Region (r9.backward) 74 80 := by
  apply region_ok
  decide +kernel

theorem back9a44b80 : Region (r9.backward) 80 83 := by
  apply region_ok
  decide +kernel

theorem back9a44b83 : Region (r9.backward) 83 89 := by
  apply region_ok
  decide +kernel

theorem back9a44b89 : Region (r9.backward) 89 93 := by
  apply region_ok
  decide +kernel

theorem back9a44b93 : Region (r9.backward) 93 96 := by
  apply region_ok
  decide +kernel

theorem back9a44 : Region (r9.backward) 44 96 :=
  (region_join (region_join (region_join back9a44b44 back9a44b48) (region_join back9a44b52 (region_join back9a44b58 back9a44b62))) (region_join (region_join back9a44b67 (region_join back9a44b74 back9a44b80)) (region_join back9a44b83 (region_join back9a44b89 back9a44b93))))


end Erdos23.N5.Tower.Data
