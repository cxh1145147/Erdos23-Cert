import Erdos23.TowerIndex2

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward2a0b0 : Region (r2.forward) 0 1 := by
  apply region_ok
  decide +kernel

theorem forward2a0 : Region (r2.forward) 0 1 :=
  forward2a0b0


end Erdos23.N5.Tower.Data
