import Erdos23.TowerRows18

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid6b0 : Region (RowTest factors (graph7 6) j6 w6) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid6 : Region (RowTest factors (graph7 6) j6 w6) 0 128 :=
  valid6b0

theorem valid39b0 : Region (RowTest factors (graph7 39) j39 w39) 0 56 := by
  apply region_ok
  decide +kernel

theorem valid39b56 : Region (RowTest factors (graph7 39) j39 w39) 56 128 := by
  apply region_ok
  decide +kernel

theorem valid39 : Region (RowTest factors (graph7 39) j39 w39) 0 128 :=
  (region_join valid39b0 valid39b56)

theorem valid52b0 : Region (RowTest factors (graph7 52) j52 w52) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid52b8 : Region (RowTest factors (graph7 52) j52 w52) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid52b16 : Region (RowTest factors (graph7 52) j52 w52) 16 32 := by
  apply region_ok
  decide +kernel

theorem valid52b32 : Region (RowTest factors (graph7 52) j52 w52) 32 80 := by
  apply region_ok
  decide +kernel

theorem valid52b80 : Region (RowTest factors (graph7 52) j52 w52) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid52 : Region (RowTest factors (graph7 52) j52 w52) 0 128 :=
  (region_join (region_join valid52b0 valid52b8) (region_join valid52b16 (region_join valid52b32 valid52b80)))

theorem valid60b0 : Region (RowTest factors (graph7 60) j60 w60) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid60b8 : Region (RowTest factors (graph7 60) j60 w60) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid60b16 : Region (RowTest factors (graph7 60) j60 w60) 16 32 := by
  apply region_ok
  decide +kernel

theorem valid60b32 : Region (RowTest factors (graph7 60) j60 w60) 32 128 := by
  apply region_ok
  decide +kernel

theorem valid60 : Region (RowTest factors (graph7 60) j60 w60) 0 128 :=
  (region_join (region_join valid60b0 valid60b8) (region_join valid60b16 valid60b32))

theorem valid99b0 : Region (RowTest factors (graph7 99) j99 w99) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid99b14 : Region (RowTest factors (graph7 99) j99 w99) 14 48 := by
  apply region_ok
  decide +kernel

theorem valid99b48 : Region (RowTest factors (graph7 99) j99 w99) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid99 : Region (RowTest factors (graph7 99) j99 w99) 0 128 :=
  (region_join valid99b0 (region_join valid99b14 valid99b48))


end Erdos23.N5.Tower.Data
