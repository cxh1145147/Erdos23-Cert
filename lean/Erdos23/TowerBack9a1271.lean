import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1271b1271 : Region (r9.backward) 1271 1280 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1280 : Region (r9.backward) 1280 1290 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1290 : Region (r9.backward) 1290 1296 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1296 : Region (r9.backward) 1296 1303 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1303 : Region (r9.backward) 1303 1308 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1308 : Region (r9.backward) 1308 1314 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1314 : Region (r9.backward) 1314 1320 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1320 : Region (r9.backward) 1320 1326 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1326 : Region (r9.backward) 1326 1333 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1333 : Region (r9.backward) 1333 1341 := by
  apply region_ok
  decide +kernel

theorem back9a1271b1341 : Region (r9.backward) 1341 1343 := by
  apply region_ok
  decide +kernel

theorem back9a1271 : Region (r9.backward) 1271 1343 :=
  (region_join (region_join (region_join back9a1271b1271 back9a1271b1280) (region_join back9a1271b1290 (region_join back9a1271b1296 back9a1271b1303))) (region_join (region_join back9a1271b1308 (region_join back9a1271b1314 back9a1271b1320)) (region_join back9a1271b1326 (region_join back9a1271b1333 back9a1271b1341))))


end Erdos23.N5.Tower.Data
