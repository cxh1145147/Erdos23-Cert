import Erdos23.TowerRows02

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid0b0 : Region (RowTest factors (graph7 0) j0 w0) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid0 : Region (RowTest factors (graph7 0) j0 w0) 0 128 :=
  valid0b0

theorem valid16b0 : Region (RowTest factors (graph7 16) j16 w16) 0 6 := by
  apply region_ok
  decide +kernel

theorem valid16b6 : Region (RowTest factors (graph7 16) j16 w16) 6 12 := by
  apply region_ok
  decide +kernel

theorem valid16b12 : Region (RowTest factors (graph7 16) j16 w16) 12 18 := by
  apply region_ok
  decide +kernel

theorem valid16b18 : Region (RowTest factors (graph7 16) j16 w16) 18 24 := by
  apply region_ok
  decide +kernel

theorem valid16b24 : Region (RowTest factors (graph7 16) j16 w16) 24 30 := by
  apply region_ok
  decide +kernel

theorem valid16b30 : Region (RowTest factors (graph7 16) j16 w16) 30 48 := by
  apply region_ok
  decide +kernel

theorem valid16b48 : Region (RowTest factors (graph7 16) j16 w16) 48 72 := by
  apply region_ok
  decide +kernel

theorem valid16b72 : Region (RowTest factors (graph7 16) j16 w16) 72 96 := by
  apply region_ok
  decide +kernel

theorem valid16b96 : Region (RowTest factors (graph7 16) j16 w16) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid16 : Region (RowTest factors (graph7 16) j16 w16) 0 128 :=
  (region_join (region_join (region_join valid16b0 valid16b6) (region_join valid16b12 valid16b18)) (region_join (region_join valid16b24 valid16b30) (region_join valid16b48 (region_join valid16b72 valid16b96))))

theorem valid23b0 : Region (RowTest factors (graph7 23) j23 w23) 0 15 := by
  apply region_ok
  decide +kernel

theorem valid23b15 : Region (RowTest factors (graph7 23) j23 w23) 15 30 := by
  apply region_ok
  decide +kernel

theorem valid23b30 : Region (RowTest factors (graph7 23) j23 w23) 30 128 := by
  apply region_ok
  decide +kernel

theorem valid23 : Region (RowTest factors (graph7 23) j23 w23) 0 128 :=
  (region_join valid23b0 (region_join valid23b15 valid23b30))

theorem valid67b0 : Region (RowTest factors (graph7 67) j67 w67) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid67 : Region (RowTest factors (graph7 67) j67 w67) 0 128 :=
  valid67b0


end Erdos23.N5.Tower.Data
