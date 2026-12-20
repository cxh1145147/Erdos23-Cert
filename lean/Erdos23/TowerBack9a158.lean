import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a158b158 : Region (r9.backward) 158 164 := by
  apply region_ok
  decide +kernel

theorem back9a158b164 : Region (r9.backward) 164 170 := by
  apply region_ok
  decide +kernel

theorem back9a158b170 : Region (r9.backward) 170 175 := by
  apply region_ok
  decide +kernel

theorem back9a158b175 : Region (r9.backward) 175 181 := by
  apply region_ok
  decide +kernel

theorem back9a158b181 : Region (r9.backward) 181 188 := by
  apply region_ok
  decide +kernel

theorem back9a158b188 : Region (r9.backward) 188 197 := by
  apply region_ok
  decide +kernel

theorem back9a158b197 : Region (r9.backward) 197 204 := by
  apply region_ok
  decide +kernel

theorem back9a158b204 : Region (r9.backward) 204 213 := by
  apply region_ok
  decide +kernel

theorem back9a158b213 : Region (r9.backward) 213 218 := by
  apply region_ok
  decide +kernel

theorem back9a158b218 : Region (r9.backward) 218 224 := by
  apply region_ok
  decide +kernel

theorem back9a158b224 : Region (r9.backward) 224 229 := by
  apply region_ok
  decide +kernel

theorem back9a158 : Region (r9.backward) 158 229 :=
  (region_join (region_join (region_join back9a158b158 back9a158b164) (region_join back9a158b170 (region_join back9a158b175 back9a158b181))) (region_join (region_join back9a158b188 (region_join back9a158b197 back9a158b204)) (region_join back9a158b213 (region_join back9a158b218 back9a158b224))))


end Erdos23.N5.Tower.Data
