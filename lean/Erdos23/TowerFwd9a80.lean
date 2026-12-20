import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a80b80 : Region (r9.forward) 80 89 := by
  apply region_ok
  decide +kernel

theorem forward9a80b89 : Region (r9.forward) 89 98 := by
  apply region_ok
  decide +kernel

theorem forward9a80b98 : Region (r9.forward) 98 107 := by
  apply region_ok
  decide +kernel

theorem forward9a80b107 : Region (r9.forward) 107 116 := by
  apply region_ok
  decide +kernel

theorem forward9a80b116 : Region (r9.forward) 116 125 := by
  apply region_ok
  decide +kernel

theorem forward9a80b125 : Region (r9.forward) 125 134 := by
  apply region_ok
  decide +kernel

theorem forward9a80b134 : Region (r9.forward) 134 143 := by
  apply region_ok
  decide +kernel

theorem forward9a80b143 : Region (r9.forward) 143 152 := by
  apply region_ok
  decide +kernel

theorem forward9a80b152 : Region (r9.forward) 152 160 := by
  apply region_ok
  decide +kernel

theorem forward9a80 : Region (r9.forward) 80 160 :=
  (region_join (region_join (region_join forward9a80b80 forward9a80b89) (region_join forward9a80b98 forward9a80b107)) (region_join (region_join forward9a80b116 forward9a80b125) (region_join forward9a80b134 (region_join forward9a80b143 forward9a80b152))))


end Erdos23.N5.Tower.Data
