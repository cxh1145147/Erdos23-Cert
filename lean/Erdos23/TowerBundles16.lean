import Erdos23.TowerRows16

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid2b0 : Region (RowTest factors (graph7 2) j2 w2) 0 18 := by
  apply region_ok
  decide +kernel

theorem valid2b18 : Region (RowTest factors (graph7 2) j2 w2) 18 36 := by
  apply region_ok
  decide +kernel

theorem valid2b36 : Region (RowTest factors (graph7 2) j2 w2) 36 54 := by
  apply region_ok
  decide +kernel

theorem valid2b54 : Region (RowTest factors (graph7 2) j2 w2) 54 96 := by
  apply region_ok
  decide +kernel

theorem valid2b96 : Region (RowTest factors (graph7 2) j2 w2) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid2 : Region (RowTest factors (graph7 2) j2 w2) 0 128 :=
  (region_join (region_join valid2b0 valid2b18) (region_join valid2b36 (region_join valid2b54 valid2b96)))

theorem valid24b0 : Region (RowTest factors (graph7 24) j24 w24) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid24b14 : Region (RowTest factors (graph7 24) j24 w24) 14 28 := by
  apply region_ok
  decide +kernel

theorem valid24b28 : Region (RowTest factors (graph7 24) j24 w24) 28 66 := by
  apply region_ok
  decide +kernel

theorem valid24b66 : Region (RowTest factors (graph7 24) j24 w24) 66 128 := by
  apply region_ok
  decide +kernel

theorem valid24 : Region (RowTest factors (graph7 24) j24 w24) 0 128 :=
  (region_join (region_join valid24b0 valid24b14) (region_join valid24b28 valid24b66))

theorem valid65b0 : Region (RowTest factors (graph7 65) j65 w65) 0 20 := by
  apply region_ok
  decide +kernel

theorem valid65b20 : Region (RowTest factors (graph7 65) j65 w65) 20 128 := by
  apply region_ok
  decide +kernel

theorem valid65 : Region (RowTest factors (graph7 65) j65 w65) 0 128 :=
  (region_join valid65b0 valid65b20)

theorem valid78b0 : Region (RowTest factors (graph7 78) j78 w78) 0 11 := by
  apply region_ok
  decide +kernel

theorem valid78b11 : Region (RowTest factors (graph7 78) j78 w78) 11 40 := by
  apply region_ok
  decide +kernel

theorem valid78b40 : Region (RowTest factors (graph7 78) j78 w78) 40 128 := by
  apply region_ok
  decide +kernel

theorem valid78 : Region (RowTest factors (graph7 78) j78 w78) 0 128 :=
  (region_join valid78b0 (region_join valid78b11 valid78b40))

theorem valid102b0 : Region (RowTest factors (graph7 102) j102 w102) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid102 : Region (RowTest factors (graph7 102) j102 w102) 0 128 :=
  valid102b0


end Erdos23.N5.Tower.Data
