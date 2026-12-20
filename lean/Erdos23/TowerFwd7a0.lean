import Erdos23.TowerIndex7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward7a0b0 : Region (r7.forward) 0 1 := by
  apply region_ok
  decide +kernel

theorem forward7a0b1 : Region (r7.forward) 1 2 := by
  apply region_ok
  decide +kernel

theorem forward7a0b2 : Region (r7.forward) 2 3 := by
  apply region_ok
  decide +kernel

theorem forward7a0b3 : Region (r7.forward) 3 4 := by
  apply region_ok
  decide +kernel

theorem forward7a0b4 : Region (r7.forward) 4 5 := by
  apply region_ok
  decide +kernel

theorem forward7a0b5 : Region (r7.forward) 5 6 := by
  apply region_ok
  decide +kernel

theorem forward7a0b6 : Region (r7.forward) 6 7 := by
  apply region_ok
  decide +kernel

theorem forward7a0b7 : Region (r7.forward) 7 8 := by
  apply region_ok
  decide +kernel

theorem forward7a0b8 : Region (r7.forward) 8 9 := by
  apply region_ok
  decide +kernel

theorem forward7a0b9 : Region (r7.forward) 9 10 := by
  apply region_ok
  decide +kernel

theorem forward7a0b10 : Region (r7.forward) 10 11 := by
  apply region_ok
  decide +kernel

theorem forward7a0b11 : Region (r7.forward) 11 12 := by
  apply region_ok
  decide +kernel

theorem forward7a0b12 : Region (r7.forward) 12 13 := by
  apply region_ok
  decide +kernel

theorem forward7a0b13 : Region (r7.forward) 13 14 := by
  apply region_ok
  decide +kernel

theorem forward7a0 : Region (r7.forward) 0 14 :=
  (region_join (region_join (region_join forward7a0b0 (region_join forward7a0b1 forward7a0b2)) (region_join (region_join forward7a0b3 forward7a0b4) (region_join forward7a0b5 forward7a0b6))) (region_join (region_join forward7a0b7 (region_join forward7a0b8 forward7a0b9)) (region_join (region_join forward7a0b10 forward7a0b11) (region_join forward7a0b12 forward7a0b13))))


end Erdos23.N5.Tower.Data
