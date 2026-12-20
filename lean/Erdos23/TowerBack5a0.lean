import Erdos23.TowerIndex5

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back5a0b0 : Region (r5.backward) 0 14 := by
  apply region_ok
  decide +kernel

theorem back5a0 : Region (r5.backward) 0 14 :=
  back5a0b0


end Erdos23.N5.Tower.Data
