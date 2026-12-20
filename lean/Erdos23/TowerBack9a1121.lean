import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1121b1121 : Region (r9.backward) 1121 1131 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1131 : Region (r9.backward) 1131 1139 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1139 : Region (r9.backward) 1139 1147 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1147 : Region (r9.backward) 1147 1153 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1153 : Region (r9.backward) 1153 1160 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1160 : Region (r9.backward) 1160 1168 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1168 : Region (r9.backward) 1168 1173 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1173 : Region (r9.backward) 1173 1178 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1178 : Region (r9.backward) 1178 1184 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1184 : Region (r9.backward) 1184 1191 := by
  apply region_ok
  decide +kernel

theorem back9a1121b1191 : Region (r9.backward) 1191 1192 := by
  apply region_ok
  decide +kernel

theorem back9a1121 : Region (r9.backward) 1121 1192 :=
  (region_join (region_join (region_join back9a1121b1121 back9a1121b1131) (region_join back9a1121b1139 (region_join back9a1121b1147 back9a1121b1153))) (region_join (region_join back9a1121b1160 (region_join back9a1121b1168 back9a1121b1173)) (region_join back9a1121b1178 (region_join back9a1121b1184 back9a1121b1191))))


end Erdos23.N5.Tower.Data
