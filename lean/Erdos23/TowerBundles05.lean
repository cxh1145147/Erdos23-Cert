import Erdos23.TowerRows05

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid36b0 : Region (RowTest factors (graph7 36) j36 w36) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid36 : Region (RowTest factors (graph7 36) j36 w36) 0 128 :=
  valid36b0

theorem valid54b0 : Region (RowTest factors (graph7 54) j54 w54) 0 4 := by
  apply region_ok
  decide +kernel

theorem valid54b4 : Region (RowTest factors (graph7 54) j54 w54) 4 8 := by
  apply region_ok
  decide +kernel

theorem valid54b8 : Region (RowTest factors (graph7 54) j54 w54) 8 12 := by
  apply region_ok
  decide +kernel

theorem valid54b12 : Region (RowTest factors (graph7 54) j54 w54) 12 16 := by
  apply region_ok
  decide +kernel

theorem valid54b16 : Region (RowTest factors (graph7 54) j54 w54) 16 24 := by
  apply region_ok
  decide +kernel

theorem valid54b24 : Region (RowTest factors (graph7 54) j54 w54) 24 32 := by
  apply region_ok
  decide +kernel

theorem valid54b32 : Region (RowTest factors (graph7 54) j54 w54) 32 48 := by
  apply region_ok
  decide +kernel

theorem valid54b48 : Region (RowTest factors (graph7 54) j54 w54) 48 80 := by
  apply region_ok
  decide +kernel

theorem valid54b80 : Region (RowTest factors (graph7 54) j54 w54) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid54 : Region (RowTest factors (graph7 54) j54 w54) 0 128 :=
  (region_join (region_join (region_join valid54b0 valid54b4) (region_join valid54b8 valid54b12)) (region_join (region_join valid54b16 valid54b24) (region_join valid54b32 (region_join valid54b48 valid54b80))))

theorem valid61b0 : Region (RowTest factors (graph7 61) j61 w61) 0 18 := by
  apply region_ok
  decide +kernel

theorem valid61b18 : Region (RowTest factors (graph7 61) j61 w61) 18 128 := by
  apply region_ok
  decide +kernel

theorem valid61 : Region (RowTest factors (graph7 61) j61 w61) 0 128 :=
  (region_join valid61b0 valid61b18)

theorem valid88b0 : Region (RowTest factors (graph7 88) j88 w88) 0 9 := by
  apply region_ok
  decide +kernel

theorem valid88b9 : Region (RowTest factors (graph7 88) j88 w88) 9 24 := by
  apply region_ok
  decide +kernel

theorem valid88b24 : Region (RowTest factors (graph7 88) j88 w88) 24 128 := by
  apply region_ok
  decide +kernel

theorem valid88 : Region (RowTest factors (graph7 88) j88 w88) 0 128 :=
  (region_join valid88b0 (region_join valid88b9 valid88b24))


end Erdos23.N5.Tower.Data
