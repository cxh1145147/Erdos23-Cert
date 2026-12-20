import Erdos23.TowerRows08

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid20b0 : Region (RowTest factors (graph7 20) j20 w20) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid20b7 : Region (RowTest factors (graph7 20) j20 w20) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid20b14 : Region (RowTest factors (graph7 20) j20 w20) 14 21 := by
  apply region_ok
  decide +kernel

theorem valid20b21 : Region (RowTest factors (graph7 20) j20 w20) 21 28 := by
  apply region_ok
  decide +kernel

theorem valid20b28 : Region (RowTest factors (graph7 20) j20 w20) 28 44 := by
  apply region_ok
  decide +kernel

theorem valid20b44 : Region (RowTest factors (graph7 20) j20 w20) 44 96 := by
  apply region_ok
  decide +kernel

theorem valid20b96 : Region (RowTest factors (graph7 20) j20 w20) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid20 : Region (RowTest factors (graph7 20) j20 w20) 0 128 :=
  (region_join (region_join valid20b0 (region_join valid20b7 valid20b14)) (region_join (region_join valid20b21 valid20b28) (region_join valid20b44 valid20b96)))

theorem valid62b0 : Region (RowTest factors (graph7 62) j62 w62) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid62b10 : Region (RowTest factors (graph7 62) j62 w62) 10 24 := by
  apply region_ok
  decide +kernel

theorem valid62b24 : Region (RowTest factors (graph7 62) j62 w62) 24 68 := by
  apply region_ok
  decide +kernel

theorem valid62b68 : Region (RowTest factors (graph7 62) j62 w62) 68 128 := by
  apply region_ok
  decide +kernel

theorem valid62 : Region (RowTest factors (graph7 62) j62 w62) 0 128 :=
  (region_join (region_join valid62b0 valid62b10) (region_join valid62b24 valid62b68))

theorem valid87b0 : Region (RowTest factors (graph7 87) j87 w87) 0 64 := by
  apply region_ok
  decide +kernel

theorem valid87b64 : Region (RowTest factors (graph7 87) j87 w87) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid87 : Region (RowTest factors (graph7 87) j87 w87) 0 128 :=
  (region_join valid87b0 valid87b64)

theorem valid103b0 : Region (RowTest factors (graph7 103) j103 w103) 0 16 := by
  apply region_ok
  decide +kernel

theorem valid103b16 : Region (RowTest factors (graph7 103) j103 w103) 16 96 := by
  apply region_ok
  decide +kernel

theorem valid103b96 : Region (RowTest factors (graph7 103) j103 w103) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid103 : Region (RowTest factors (graph7 103) j103 w103) 0 128 :=
  (region_join valid103b0 (region_join valid103b16 valid103b96))


end Erdos23.N5.Tower.Data
