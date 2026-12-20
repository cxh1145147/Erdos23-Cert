import Erdos23.TowerRows06

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid8b0 : Region (RowTest factors (graph7 8) j8 w8) 0 9 := by
  apply region_ok
  decide +kernel

theorem valid8b9 : Region (RowTest factors (graph7 8) j8 w8) 9 18 := by
  apply region_ok
  decide +kernel

theorem valid8b18 : Region (RowTest factors (graph7 8) j8 w8) 18 27 := by
  apply region_ok
  decide +kernel

theorem valid8b27 : Region (RowTest factors (graph7 8) j8 w8) 27 40 := by
  apply region_ok
  decide +kernel

theorem valid8b40 : Region (RowTest factors (graph7 8) j8 w8) 40 58 := by
  apply region_ok
  decide +kernel

theorem valid8b58 : Region (RowTest factors (graph7 8) j8 w8) 58 88 := by
  apply region_ok
  decide +kernel

theorem valid8b88 : Region (RowTest factors (graph7 8) j8 w8) 88 124 := by
  apply region_ok
  decide +kernel

theorem valid8b124 : Region (RowTest factors (graph7 8) j8 w8) 124 128 := by
  apply region_ok
  decide +kernel

theorem valid8 : Region (RowTest factors (graph7 8) j8 w8) 0 128 :=
  (region_join (region_join (region_join valid8b0 valid8b9) (region_join valid8b18 valid8b27)) (region_join (region_join valid8b40 valid8b58) (region_join valid8b88 valid8b124)))

theorem valid70b0 : Region (RowTest factors (graph7 70) j70 w70) 0 80 := by
  apply region_ok
  decide +kernel

theorem valid70b80 : Region (RowTest factors (graph7 70) j70 w70) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid70 : Region (RowTest factors (graph7 70) j70 w70) 0 128 :=
  (region_join valid70b0 valid70b80)

theorem valid81b0 : Region (RowTest factors (graph7 81) j81 w81) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid81b10 : Region (RowTest factors (graph7 81) j81 w81) 10 32 := by
  apply region_ok
  decide +kernel

theorem valid81b32 : Region (RowTest factors (graph7 81) j81 w81) 32 112 := by
  apply region_ok
  decide +kernel

theorem valid81b112 : Region (RowTest factors (graph7 81) j81 w81) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid81 : Region (RowTest factors (graph7 81) j81 w81) 0 128 :=
  (region_join (region_join valid81b0 valid81b10) (region_join valid81b32 valid81b112))

theorem valid104b0 : Region (RowTest factors (graph7 104) j104 w104) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid104b14 : Region (RowTest factors (graph7 104) j104 w104) 14 80 := by
  apply region_ok
  decide +kernel

theorem valid104b80 : Region (RowTest factors (graph7 104) j104 w104) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid104 : Region (RowTest factors (graph7 104) j104 w104) 0 128 :=
  (region_join valid104b0 (region_join valid104b14 valid104b80))


end Erdos23.N5.Tower.Data
