import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back8a0b0 : Region (r8.backward) 0 4 := by
  apply region_ok
  decide +kernel

theorem back8a0b4 : Region (r8.backward) 4 10 := by
  apply region_ok
  decide +kernel

theorem back8a0b10 : Region (r8.backward) 10 14 := by
  apply region_ok
  decide +kernel

theorem back8a0b14 : Region (r8.backward) 14 22 := by
  apply region_ok
  decide +kernel

theorem back8a0b22 : Region (r8.backward) 22 27 := by
  apply region_ok
  decide +kernel

theorem back8a0b27 : Region (r8.backward) 27 37 := by
  apply region_ok
  decide +kernel

theorem back8a0b37 : Region (r8.backward) 37 44 := by
  apply region_ok
  decide +kernel

theorem back8a0b44 : Region (r8.backward) 44 55 := by
  apply region_ok
  decide +kernel

theorem back8a0b55 : Region (r8.backward) 55 61 := by
  apply region_ok
  decide +kernel

theorem back8a0b61 : Region (r8.backward) 61 67 := by
  apply region_ok
  decide +kernel

theorem back8a0b67 : Region (r8.backward) 67 71 := by
  apply region_ok
  decide +kernel

theorem back8a0 : Region (r8.backward) 0 71 :=
  (region_join (region_join (region_join back8a0b0 back8a0b4) (region_join back8a0b10 (region_join back8a0b14 back8a0b22))) (region_join (region_join back8a0b27 (region_join back8a0b37 back8a0b44)) (region_join back8a0b55 (region_join back8a0b61 back8a0b67))))


end Erdos23.N5.Tower.Data
