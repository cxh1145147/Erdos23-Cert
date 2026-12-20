import Erdos23.TowerRows01

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid19b0 : Region (RowTest factors (graph7 19) j19 w19) 0 3 := by
  apply region_ok
  decide +kernel

theorem valid19b3 : Region (RowTest factors (graph7 19) j19 w19) 3 6 := by
  apply region_ok
  decide +kernel

theorem valid19b6 : Region (RowTest factors (graph7 19) j19 w19) 6 9 := by
  apply region_ok
  decide +kernel

theorem valid19b9 : Region (RowTest factors (graph7 19) j19 w19) 9 12 := by
  apply region_ok
  decide +kernel

theorem valid19b12 : Region (RowTest factors (graph7 19) j19 w19) 12 15 := by
  apply region_ok
  decide +kernel

theorem valid19b15 : Region (RowTest factors (graph7 19) j19 w19) 15 18 := by
  apply region_ok
  decide +kernel

theorem valid19b18 : Region (RowTest factors (graph7 19) j19 w19) 18 21 := by
  apply region_ok
  decide +kernel

theorem valid19b21 : Region (RowTest factors (graph7 19) j19 w19) 21 24 := by
  apply region_ok
  decide +kernel

theorem valid19b24 : Region (RowTest factors (graph7 19) j19 w19) 24 27 := by
  apply region_ok
  decide +kernel

theorem valid19b27 : Region (RowTest factors (graph7 19) j19 w19) 27 30 := by
  apply region_ok
  decide +kernel

theorem valid19b30 : Region (RowTest factors (graph7 19) j19 w19) 30 36 := by
  apply region_ok
  decide +kernel

theorem valid19b36 : Region (RowTest factors (graph7 19) j19 w19) 36 48 := by
  apply region_ok
  decide +kernel

theorem valid19b48 : Region (RowTest factors (graph7 19) j19 w19) 48 60 := by
  apply region_ok
  decide +kernel

theorem valid19b60 : Region (RowTest factors (graph7 19) j19 w19) 60 80 := by
  apply region_ok
  decide +kernel

theorem valid19b80 : Region (RowTest factors (graph7 19) j19 w19) 80 112 := by
  apply region_ok
  decide +kernel

theorem valid19b112 : Region (RowTest factors (graph7 19) j19 w19) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid19 : Region (RowTest factors (graph7 19) j19 w19) 0 128 :=
  (region_join (region_join (region_join (region_join valid19b0 valid19b3) (region_join valid19b6 valid19b9)) (region_join (region_join valid19b12 valid19b15) (region_join valid19b18 valid19b21))) (region_join (region_join (region_join valid19b24 valid19b27) (region_join valid19b30 valid19b36)) (region_join (region_join valid19b48 valid19b60) (region_join valid19b80 valid19b112))))

theorem valid89b0 : Region (RowTest factors (graph7 89) j89 w89) 0 32 := by
  apply region_ok
  decide +kernel

theorem valid89b32 : Region (RowTest factors (graph7 89) j89 w89) 32 128 := by
  apply region_ok
  decide +kernel

theorem valid89 : Region (RowTest factors (graph7 89) j89 w89) 0 128 :=
  (region_join valid89b0 valid89b32)

theorem valid97b0 : Region (RowTest factors (graph7 97) j97 w97) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid97 : Region (RowTest factors (graph7 97) j97 w97) 0 128 :=
  valid97b0


end Erdos23.N5.Tower.Data
