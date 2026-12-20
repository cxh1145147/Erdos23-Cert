import Erdos23.TowerRows12

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid13b0 : Region (RowTest factors (graph7 13) j13 w13) 0 48 := by
  apply region_ok
  decide +kernel

theorem valid13b48 : Region (RowTest factors (graph7 13) j13 w13) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid13 : Region (RowTest factors (graph7 13) j13 w13) 0 128 :=
  (region_join valid13b0 valid13b48)

theorem valid27b0 : Region (RowTest factors (graph7 27) j27 w27) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid27b8 : Region (RowTest factors (graph7 27) j27 w27) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid27b16 : Region (RowTest factors (graph7 27) j27 w27) 16 24 := by
  apply region_ok
  decide +kernel

theorem valid27b24 : Region (RowTest factors (graph7 27) j27 w27) 24 32 := by
  apply region_ok
  decide +kernel

theorem valid27b32 : Region (RowTest factors (graph7 27) j27 w27) 32 96 := by
  apply region_ok
  decide +kernel

theorem valid27b96 : Region (RowTest factors (graph7 27) j27 w27) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid27 : Region (RowTest factors (graph7 27) j27 w27) 0 128 :=
  (region_join (region_join valid27b0 (region_join valid27b8 valid27b16)) (region_join valid27b24 (region_join valid27b32 valid27b96)))

theorem valid50b0 : Region (RowTest factors (graph7 50) j50 w50) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid50b14 : Region (RowTest factors (graph7 50) j50 w50) 14 48 := by
  apply region_ok
  decide +kernel

theorem valid50b48 : Region (RowTest factors (graph7 50) j50 w50) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid50 : Region (RowTest factors (graph7 50) j50 w50) 0 128 :=
  (region_join valid50b0 (region_join valid50b14 valid50b48))

theorem valid59b0 : Region (RowTest factors (graph7 59) j59 w59) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid59b10 : Region (RowTest factors (graph7 59) j59 w59) 10 24 := by
  apply region_ok
  decide +kernel

theorem valid59b24 : Region (RowTest factors (graph7 59) j59 w59) 24 80 := by
  apply region_ok
  decide +kernel

theorem valid59b80 : Region (RowTest factors (graph7 59) j59 w59) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid59 : Region (RowTest factors (graph7 59) j59 w59) 0 128 :=
  (region_join (region_join valid59b0 valid59b10) (region_join valid59b24 valid59b80))

theorem valid90b0 : Region (RowTest factors (graph7 90) j90 w90) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid90 : Region (RowTest factors (graph7 90) j90 w90) 0 128 :=
  valid90b0


end Erdos23.N5.Tower.Data
