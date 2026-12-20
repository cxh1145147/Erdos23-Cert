import Erdos23.TowerRows20

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid1b0 : Region (RowTest factors (graph7 1) j1 w1) 0 50 := by
  apply region_ok
  decide +kernel

theorem valid1b50 : Region (RowTest factors (graph7 1) j1 w1) 50 128 := by
  apply region_ok
  decide +kernel

theorem valid1 : Region (RowTest factors (graph7 1) j1 w1) 0 128 :=
  (region_join valid1b0 valid1b50)

theorem valid46b0 : Region (RowTest factors (graph7 46) j46 w46) 0 9 := by
  apply region_ok
  decide +kernel

theorem valid46b9 : Region (RowTest factors (graph7 46) j46 w46) 9 20 := by
  apply region_ok
  decide +kernel

theorem valid46b20 : Region (RowTest factors (graph7 46) j46 w46) 20 44 := by
  apply region_ok
  decide +kernel

theorem valid46b44 : Region (RowTest factors (graph7 46) j46 w46) 44 112 := by
  apply region_ok
  decide +kernel

theorem valid46b112 : Region (RowTest factors (graph7 46) j46 w46) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid46 : Region (RowTest factors (graph7 46) j46 w46) 0 128 :=
  (region_join (region_join valid46b0 valid46b9) (region_join valid46b20 (region_join valid46b44 valid46b112)))

theorem valid80b0 : Region (RowTest factors (graph7 80) j80 w80) 0 24 := by
  apply region_ok
  decide +kernel

theorem valid80b24 : Region (RowTest factors (graph7 80) j80 w80) 24 128 := by
  apply region_ok
  decide +kernel

theorem valid80 : Region (RowTest factors (graph7 80) j80 w80) 0 128 :=
  (region_join valid80b0 valid80b24)

theorem valid82b0 : Region (RowTest factors (graph7 82) j82 w82) 0 6 := by
  apply region_ok
  decide +kernel

theorem valid82b6 : Region (RowTest factors (graph7 82) j82 w82) 6 12 := by
  apply region_ok
  decide +kernel

theorem valid82b12 : Region (RowTest factors (graph7 82) j82 w82) 12 24 := by
  apply region_ok
  decide +kernel

theorem valid82b24 : Region (RowTest factors (graph7 82) j82 w82) 24 64 := by
  apply region_ok
  decide +kernel

theorem valid82b64 : Region (RowTest factors (graph7 82) j82 w82) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid82 : Region (RowTest factors (graph7 82) j82 w82) 0 128 :=
  (region_join (region_join valid82b0 valid82b6) (region_join valid82b12 (region_join valid82b24 valid82b64)))

theorem valid94b0 : Region (RowTest factors (graph7 94) j94 w94) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid94 : Region (RowTest factors (graph7 94) j94 w94) 0 128 :=
  valid94b0


end Erdos23.N5.Tower.Data
