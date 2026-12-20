import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back8a155b155 : Region (r8.backward) 155 164 := by
  apply region_ok
  decide +kernel

theorem back8a155b164 : Region (r8.backward) 164 172 := by
  apply region_ok
  decide +kernel

theorem back8a155b172 : Region (r8.backward) 172 178 := by
  apply region_ok
  decide +kernel

theorem back8a155b178 : Region (r8.backward) 178 186 := by
  apply region_ok
  decide +kernel

theorem back8a155b186 : Region (r8.backward) 186 198 := by
  apply region_ok
  decide +kernel

theorem back8a155b198 : Region (r8.backward) 198 210 := by
  apply region_ok
  decide +kernel

theorem back8a155b210 : Region (r8.backward) 210 218 := by
  apply region_ok
  decide +kernel

theorem back8a155b218 : Region (r8.backward) 218 229 := by
  apply region_ok
  decide +kernel

theorem back8a155b229 : Region (r8.backward) 229 239 := by
  apply region_ok
  decide +kernel

theorem back8a155b239 : Region (r8.backward) 239 246 := by
  apply region_ok
  decide +kernel

theorem back8a155b246 : Region (r8.backward) 246 249 := by
  apply region_ok
  decide +kernel

theorem back8a155 : Region (r8.backward) 155 249 :=
  (region_join (region_join (region_join back8a155b155 back8a155b164) (region_join back8a155b172 (region_join back8a155b178 back8a155b186))) (region_join (region_join back8a155b198 (region_join back8a155b210 back8a155b218)) (region_join back8a155b229 (region_join back8a155b239 back8a155b246))))


end Erdos23.N5.Tower.Data
