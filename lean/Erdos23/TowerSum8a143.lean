import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a143b143 : Region (allAt 256 finalTest) 143 144 := by
  apply region_ok
  decide +kernel

theorem check8a143b144 : Region (allAt 256 finalTest) 144 145 := by
  apply region_ok
  decide +kernel

theorem check8a143b145 : Region (allAt 256 finalTest) 145 146 := by
  apply region_ok
  decide +kernel

theorem check8a143b146 : Region (allAt 256 finalTest) 146 147 := by
  apply region_ok
  decide +kernel

theorem check8a143b147 : Region (allAt 256 finalTest) 147 148 := by
  apply region_ok
  decide +kernel

theorem check8a143b148 : Region (allAt 256 finalTest) 148 149 := by
  apply region_ok
  decide +kernel

theorem check8a143b149 : Region (allAt 256 finalTest) 149 150 := by
  apply region_ok
  decide +kernel

theorem check8a143 : Region (allAt 256 finalTest) 143 150 :=
  (region_join (region_join check8a143b143 (region_join check8a143b144 check8a143b145)) (region_join (region_join check8a143b146 check8a143b147) (region_join check8a143b148 check8a143b149)))


end Erdos23.N5.Tower.Data
