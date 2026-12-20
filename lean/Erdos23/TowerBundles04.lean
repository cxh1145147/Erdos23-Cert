import Erdos23.TowerRows04

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid5b0 : Region (RowTest factors (graph7 5) j5 w5) 0 42 := by
  apply region_ok
  decide +kernel

theorem valid5b42 : Region (RowTest factors (graph7 5) j5 w5) 42 128 := by
  apply region_ok
  decide +kernel

theorem valid5 : Region (RowTest factors (graph7 5) j5 w5) 0 128 :=
  (region_join valid5b0 valid5b42)

theorem valid9b0 : Region (RowTest factors (graph7 9) j9 w9) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid9b8 : Region (RowTest factors (graph7 9) j9 w9) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid9b16 : Region (RowTest factors (graph7 9) j9 w9) 16 24 := by
  apply region_ok
  decide +kernel

theorem valid9b24 : Region (RowTest factors (graph7 9) j9 w9) 24 32 := by
  apply region_ok
  decide +kernel

theorem valid9b32 : Region (RowTest factors (graph7 9) j9 w9) 32 48 := by
  apply region_ok
  decide +kernel

theorem valid9b48 : Region (RowTest factors (graph7 9) j9 w9) 48 64 := by
  apply region_ok
  decide +kernel

theorem valid9b64 : Region (RowTest factors (graph7 9) j9 w9) 64 96 := by
  apply region_ok
  decide +kernel

theorem valid9b96 : Region (RowTest factors (graph7 9) j9 w9) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid9 : Region (RowTest factors (graph7 9) j9 w9) 0 128 :=
  (region_join (region_join (region_join valid9b0 valid9b8) (region_join valid9b16 valid9b24)) (region_join (region_join valid9b32 valid9b48) (region_join valid9b64 valid9b96)))

theorem valid48b0 : Region (RowTest factors (graph7 48) j48 w48) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid48 : Region (RowTest factors (graph7 48) j48 w48) 0 128 :=
  valid48b0

theorem valid53b0 : Region (RowTest factors (graph7 53) j53 w53) 0 13 := by
  apply region_ok
  decide +kernel

theorem valid53b13 : Region (RowTest factors (graph7 53) j53 w53) 13 40 := by
  apply region_ok
  decide +kernel

theorem valid53b40 : Region (RowTest factors (graph7 53) j53 w53) 40 128 := by
  apply region_ok
  decide +kernel

theorem valid53 : Region (RowTest factors (graph7 53) j53 w53) 0 128 :=
  (region_join valid53b0 (region_join valid53b13 valid53b40))


end Erdos23.N5.Tower.Data
