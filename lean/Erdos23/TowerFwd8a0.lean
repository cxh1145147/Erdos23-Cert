import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward8a0b0 : Region (r8.forward) 0 9 := by
  apply region_ok
  decide +kernel

theorem forward8a0b9 : Region (r8.forward) 9 18 := by
  apply region_ok
  decide +kernel

theorem forward8a0b18 : Region (r8.forward) 18 27 := by
  apply region_ok
  decide +kernel

theorem forward8a0b27 : Region (r8.forward) 27 36 := by
  apply region_ok
  decide +kernel

theorem forward8a0b36 : Region (r8.forward) 36 45 := by
  apply region_ok
  decide +kernel

theorem forward8a0b45 : Region (r8.forward) 45 54 := by
  apply region_ok
  decide +kernel

theorem forward8a0b54 : Region (r8.forward) 54 63 := by
  apply region_ok
  decide +kernel

theorem forward8a0b63 : Region (r8.forward) 63 72 := by
  apply region_ok
  decide +kernel

theorem forward8a0b72 : Region (r8.forward) 72 81 := by
  apply region_ok
  decide +kernel

theorem forward8a0b81 : Region (r8.forward) 81 90 := by
  apply region_ok
  decide +kernel

theorem forward8a0b90 : Region (r8.forward) 90 99 := by
  apply region_ok
  decide +kernel

theorem forward8a0b99 : Region (r8.forward) 99 107 := by
  apply region_ok
  decide +kernel

theorem forward8a0 : Region (r8.forward) 0 107 :=
  (region_join (region_join (region_join forward8a0b0 (region_join forward8a0b9 forward8a0b18)) (region_join forward8a0b27 (region_join forward8a0b36 forward8a0b45))) (region_join (region_join forward8a0b54 (region_join forward8a0b63 forward8a0b72)) (region_join forward8a0b81 (region_join forward8a0b90 forward8a0b99))))


end Erdos23.N5.Tower.Data
