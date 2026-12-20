import Erdos23.TowerRows15

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid40b0 : Region (RowTest factors (graph7 40) j40 w40) 0 12 := by
  apply region_ok
  decide +kernel

theorem valid40b12 : Region (RowTest factors (graph7 40) j40 w40) 12 32 := by
  apply region_ok
  decide +kernel

theorem valid40b32 : Region (RowTest factors (graph7 40) j40 w40) 32 64 := by
  apply region_ok
  decide +kernel

theorem valid40b64 : Region (RowTest factors (graph7 40) j40 w40) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid40 : Region (RowTest factors (graph7 40) j40 w40) 0 128 :=
  (region_join (region_join valid40b0 valid40b12) (region_join valid40b32 valid40b64))

theorem valid43b0 : Region (RowTest factors (graph7 43) j43 w43) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid43b8 : Region (RowTest factors (graph7 43) j43 w43) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid43b16 : Region (RowTest factors (graph7 43) j43 w43) 16 32 := by
  apply region_ok
  decide +kernel

theorem valid43b32 : Region (RowTest factors (graph7 43) j43 w43) 32 64 := by
  apply region_ok
  decide +kernel

theorem valid43b64 : Region (RowTest factors (graph7 43) j43 w43) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid43 : Region (RowTest factors (graph7 43) j43 w43) 0 128 :=
  (region_join (region_join valid43b0 valid43b8) (region_join valid43b16 (region_join valid43b32 valid43b64)))

theorem valid77b0 : Region (RowTest factors (graph7 77) j77 w77) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid77b10 : Region (RowTest factors (graph7 77) j77 w77) 10 32 := by
  apply region_ok
  decide +kernel

theorem valid77b32 : Region (RowTest factors (graph7 77) j77 w77) 32 128 := by
  apply region_ok
  decide +kernel

theorem valid77 : Region (RowTest factors (graph7 77) j77 w77) 0 128 :=
  (region_join valid77b0 (region_join valid77b10 valid77b32))

theorem valid92b0 : Region (RowTest factors (graph7 92) j92 w92) 0 16 := by
  apply region_ok
  decide +kernel

theorem valid92b16 : Region (RowTest factors (graph7 92) j92 w92) 16 128 := by
  apply region_ok
  decide +kernel

theorem valid92 : Region (RowTest factors (graph7 92) j92 w92) 0 128 :=
  (region_join valid92b0 valid92b16)

theorem valid98b0 : Region (RowTest factors (graph7 98) j98 w98) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid98 : Region (RowTest factors (graph7 98) j98 w98) 0 128 :=
  valid98b0


end Erdos23.N5.Tower.Data
