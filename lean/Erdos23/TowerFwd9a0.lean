import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a0b0 : Region (r9.forward) 0 9 := by
  apply region_ok
  decide +kernel

theorem forward9a0b9 : Region (r9.forward) 9 18 := by
  apply region_ok
  decide +kernel

theorem forward9a0b18 : Region (r9.forward) 18 27 := by
  apply region_ok
  decide +kernel

theorem forward9a0b27 : Region (r9.forward) 27 36 := by
  apply region_ok
  decide +kernel

theorem forward9a0b36 : Region (r9.forward) 36 45 := by
  apply region_ok
  decide +kernel

theorem forward9a0b45 : Region (r9.forward) 45 54 := by
  apply region_ok
  decide +kernel

theorem forward9a0b54 : Region (r9.forward) 54 63 := by
  apply region_ok
  decide +kernel

theorem forward9a0b63 : Region (r9.forward) 63 72 := by
  apply region_ok
  decide +kernel

theorem forward9a0b72 : Region (r9.forward) 72 80 := by
  apply region_ok
  decide +kernel

theorem forward9a0 : Region (r9.forward) 0 80 :=
  (region_join (region_join (region_join forward9a0b0 forward9a0b9) (region_join forward9a0b18 forward9a0b27)) (region_join (region_join forward9a0b36 forward9a0b45) (region_join forward9a0b54 (region_join forward9a0b63 forward9a0b72))))


end Erdos23.N5.Tower.Data
