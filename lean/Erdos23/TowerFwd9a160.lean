import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem forward9a160b160 : Region (r9.forward) 160 169 := by
  apply region_ok
  decide +kernel

theorem forward9a160b169 : Region (r9.forward) 169 178 := by
  apply region_ok
  decide +kernel

theorem forward9a160b178 : Region (r9.forward) 178 187 := by
  apply region_ok
  decide +kernel

theorem forward9a160b187 : Region (r9.forward) 187 196 := by
  apply region_ok
  decide +kernel

theorem forward9a160b196 : Region (r9.forward) 196 205 := by
  apply region_ok
  decide +kernel

theorem forward9a160b205 : Region (r9.forward) 205 214 := by
  apply region_ok
  decide +kernel

theorem forward9a160b214 : Region (r9.forward) 214 223 := by
  apply region_ok
  decide +kernel

theorem forward9a160b223 : Region (r9.forward) 223 232 := by
  apply region_ok
  decide +kernel

theorem forward9a160b232 : Region (r9.forward) 232 240 := by
  apply region_ok
  decide +kernel

theorem forward9a160 : Region (r9.forward) 160 240 :=
  (region_join (region_join (region_join forward9a160b160 forward9a160b169) (region_join forward9a160b178 forward9a160b187)) (region_join (region_join forward9a160b196 forward9a160b205) (region_join forward9a160b214 (region_join forward9a160b223 forward9a160b232))))


end Erdos23.N5.Tower.Data
