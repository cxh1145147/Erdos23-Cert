import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1192b1192 : Region (r9.backward) 1192 1198 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1198 : Region (r9.backward) 1198 1205 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1205 : Region (r9.backward) 1205 1211 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1211 : Region (r9.backward) 1211 1218 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1218 : Region (r9.backward) 1218 1226 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1226 : Region (r9.backward) 1226 1234 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1234 : Region (r9.backward) 1234 1242 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1242 : Region (r9.backward) 1242 1249 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1249 : Region (r9.backward) 1249 1257 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1257 : Region (r9.backward) 1257 1266 := by
  apply region_ok
  decide +kernel

theorem back9a1192b1266 : Region (r9.backward) 1266 1271 := by
  apply region_ok
  decide +kernel

theorem back9a1192 : Region (r9.backward) 1192 1271 :=
  (region_join (region_join (region_join back9a1192b1192 back9a1192b1198) (region_join back9a1192b1205 (region_join back9a1192b1211 back9a1192b1218))) (region_join (region_join back9a1192b1226 (region_join back9a1192b1234 back9a1192b1242)) (region_join back9a1192b1249 (region_join back9a1192b1257 back9a1192b1266))))


end Erdos23.N5.Tower.Data
