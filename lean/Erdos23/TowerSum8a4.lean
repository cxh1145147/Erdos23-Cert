import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a4b4 : Region (allAt 256 finalTest) 4 5 := by
  apply region_ok
  decide +kernel

theorem check8a4 : Region (allAt 256 finalTest) 4 5 :=
  check8a4b4


end Erdos23.N5.Tower.Data
