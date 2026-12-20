import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a3b3 : Region (allAt 256 finalTest) 3 4 := by
  apply region_ok
  decide +kernel

theorem check8a3 : Region (allAt 256 finalTest) 3 4 :=
  check8a3b3


end Erdos23.N5.Tower.Data
