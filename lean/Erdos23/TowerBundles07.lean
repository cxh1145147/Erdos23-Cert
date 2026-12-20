import Erdos23.TowerRows07

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid17b0 : Region (RowTest factors (graph7 17) j17 w17) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid17b7 : Region (RowTest factors (graph7 17) j17 w17) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid17b14 : Region (RowTest factors (graph7 17) j17 w17) 14 21 := by
  apply region_ok
  decide +kernel

theorem valid17b21 : Region (RowTest factors (graph7 17) j17 w17) 21 28 := by
  apply region_ok
  decide +kernel

theorem valid17b28 : Region (RowTest factors (graph7 17) j17 w17) 28 44 := by
  apply region_ok
  decide +kernel

theorem valid17b44 : Region (RowTest factors (graph7 17) j17 w17) 44 80 := by
  apply region_ok
  decide +kernel

theorem valid17b80 : Region (RowTest factors (graph7 17) j17 w17) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid17 : Region (RowTest factors (graph7 17) j17 w17) 0 128 :=
  (region_join (region_join valid17b0 (region_join valid17b7 valid17b14)) (region_join (region_join valid17b21 valid17b28) (region_join valid17b44 valid17b80)))

theorem valid33b0 : Region (RowTest factors (graph7 33) j33 w33) 0 18 := by
  apply region_ok
  decide +kernel

theorem valid33b18 : Region (RowTest factors (graph7 33) j33 w33) 18 96 := by
  apply region_ok
  decide +kernel

theorem valid33b96 : Region (RowTest factors (graph7 33) j33 w33) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid33 : Region (RowTest factors (graph7 33) j33 w33) 0 128 :=
  (region_join valid33b0 (region_join valid33b18 valid33b96))

theorem valid58b0 : Region (RowTest factors (graph7 58) j58 w58) 0 11 := by
  apply region_ok
  decide +kernel

theorem valid58b11 : Region (RowTest factors (graph7 58) j58 w58) 11 28 := by
  apply region_ok
  decide +kernel

theorem valid58b28 : Region (RowTest factors (graph7 58) j58 w58) 28 112 := by
  apply region_ok
  decide +kernel

theorem valid58b112 : Region (RowTest factors (graph7 58) j58 w58) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid58 : Region (RowTest factors (graph7 58) j58 w58) 0 128 :=
  (region_join (region_join valid58b0 valid58b11) (region_join valid58b28 valid58b112))

theorem valid66b0 : Region (RowTest factors (graph7 66) j66 w66) 0 64 := by
  apply region_ok
  decide +kernel

theorem valid66b64 : Region (RowTest factors (graph7 66) j66 w66) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid66 : Region (RowTest factors (graph7 66) j66 w66) 0 128 :=
  (region_join valid66b0 valid66b64)


end Erdos23.N5.Tower.Data
