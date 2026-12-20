import Erdos23.TowerRows14

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid4b0 : Region (RowTest factors (graph7 4) j4 w4) 0 21 := by
  apply region_ok
  decide +kernel

theorem valid4b21 : Region (RowTest factors (graph7 4) j4 w4) 21 42 := by
  apply region_ok
  decide +kernel

theorem valid4b42 : Region (RowTest factors (graph7 4) j4 w4) 42 63 := by
  apply region_ok
  decide +kernel

theorem valid4b63 : Region (RowTest factors (graph7 4) j4 w4) 63 128 := by
  apply region_ok
  decide +kernel

theorem valid4 : Region (RowTest factors (graph7 4) j4 w4) 0 128 :=
  (region_join (region_join valid4b0 valid4b21) (region_join valid4b42 valid4b63))

theorem valid29b0 : Region (RowTest factors (graph7 29) j29 w29) 0 15 := by
  apply region_ok
  decide +kernel

theorem valid29b15 : Region (RowTest factors (graph7 29) j29 w29) 15 30 := by
  apply region_ok
  decide +kernel

theorem valid29b30 : Region (RowTest factors (graph7 29) j29 w29) 30 128 := by
  apply region_ok
  decide +kernel

theorem valid29 : Region (RowTest factors (graph7 29) j29 w29) 0 128 :=
  (region_join valid29b0 (region_join valid29b15 valid29b30))

theorem valid37b0 : Region (RowTest factors (graph7 37) j37 w37) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid37b10 : Region (RowTest factors (graph7 37) j37 w37) 10 24 := by
  apply region_ok
  decide +kernel

theorem valid37b24 : Region (RowTest factors (graph7 37) j37 w37) 24 44 := by
  apply region_ok
  decide +kernel

theorem valid37b44 : Region (RowTest factors (graph7 37) j37 w37) 44 80 := by
  apply region_ok
  decide +kernel

theorem valid37b80 : Region (RowTest factors (graph7 37) j37 w37) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid37 : Region (RowTest factors (graph7 37) j37 w37) 0 128 :=
  (region_join (region_join valid37b0 valid37b10) (region_join valid37b24 (region_join valid37b44 valid37b80)))

theorem valid72b0 : Region (RowTest factors (graph7 72) j72 w72) 0 28 := by
  apply region_ok
  decide +kernel

theorem valid72b28 : Region (RowTest factors (graph7 72) j72 w72) 28 128 := by
  apply region_ok
  decide +kernel

theorem valid72 : Region (RowTest factors (graph7 72) j72 w72) 0 128 :=
  (region_join valid72b0 valid72b28)

theorem valid91b0 : Region (RowTest factors (graph7 91) j91 w91) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid91 : Region (RowTest factors (graph7 91) j91 w91) 0 128 :=
  valid91b0


end Erdos23.N5.Tower.Data
