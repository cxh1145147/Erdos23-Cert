import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a0b0 : Region (r9.backward) 0 3 := by
  apply region_ok
  decide +kernel

theorem back9a0b3 : Region (r9.backward) 3 4 := by
  apply region_ok
  decide +kernel

theorem back9a0b4 : Region (r9.backward) 4 5 := by
  apply region_ok
  decide +kernel

theorem back9a0b5 : Region (r9.backward) 5 7 := by
  apply region_ok
  decide +kernel

theorem back9a0b7 : Region (r9.backward) 7 12 := by
  apply region_ok
  decide +kernel

theorem back9a0b12 : Region (r9.backward) 12 14 := by
  apply region_ok
  decide +kernel

theorem back9a0b14 : Region (r9.backward) 14 16 := by
  apply region_ok
  decide +kernel

theorem back9a0b16 : Region (r9.backward) 16 22 := by
  apply region_ok
  decide +kernel

theorem back9a0b22 : Region (r9.backward) 22 26 := by
  apply region_ok
  decide +kernel

theorem back9a0b26 : Region (r9.backward) 26 29 := by
  apply region_ok
  decide +kernel

theorem back9a0b29 : Region (r9.backward) 29 34 := by
  apply region_ok
  decide +kernel

theorem back9a0b34 : Region (r9.backward) 34 41 := by
  apply region_ok
  decide +kernel

theorem back9a0b41 : Region (r9.backward) 41 44 := by
  apply region_ok
  decide +kernel

theorem back9a0 : Region (r9.backward) 0 44 :=
  (region_join (region_join (region_join back9a0b0 (region_join back9a0b3 back9a0b4)) (region_join back9a0b5 (region_join back9a0b7 back9a0b12))) (region_join (region_join back9a0b14 (region_join back9a0b16 back9a0b22)) (region_join (region_join back9a0b26 back9a0b29) (region_join back9a0b34 back9a0b41))))


end Erdos23.N5.Tower.Data
