import Erdos23.TowerIndex3

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward3a0b0 : Region (r3.forward) 0 2 := by
  apply region_ok
  decide +kernel

theorem forward3a0 : Region (r3.forward) 0 2 :=
  forward3a0b0


end Erdos23.N5.Tower.Data
