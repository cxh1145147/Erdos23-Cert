import Erdos23.TowerRows09

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid7b0 : Region (RowTest factors (graph7 7) j7 w7) 0 25 := by
  apply region_ok
  decide +kernel

theorem valid7b25 : Region (RowTest factors (graph7 7) j7 w7) 25 68 := by
  apply region_ok
  decide +kernel

theorem valid7b68 : Region (RowTest factors (graph7 7) j7 w7) 68 128 := by
  apply region_ok
  decide +kernel

theorem valid7 : Region (RowTest factors (graph7 7) j7 w7) 0 128 :=
  (region_join valid7b0 (region_join valid7b25 valid7b68))

theorem valid38b0 : Region (RowTest factors (graph7 38) j38 w38) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid38b7 : Region (RowTest factors (graph7 38) j38 w38) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid38b14 : Region (RowTest factors (graph7 38) j38 w38) 14 26 := by
  apply region_ok
  decide +kernel

theorem valid38b26 : Region (RowTest factors (graph7 38) j38 w38) 26 40 := by
  apply region_ok
  decide +kernel

theorem valid38b40 : Region (RowTest factors (graph7 38) j38 w38) 40 60 := by
  apply region_ok
  decide +kernel

theorem valid38b60 : Region (RowTest factors (graph7 38) j38 w38) 60 112 := by
  apply region_ok
  decide +kernel

theorem valid38b112 : Region (RowTest factors (graph7 38) j38 w38) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid38 : Region (RowTest factors (graph7 38) j38 w38) 0 128 :=
  (region_join (region_join valid38b0 (region_join valid38b7 valid38b14)) (region_join (region_join valid38b26 valid38b40) (region_join valid38b60 valid38b112)))

theorem valid100b0 : Region (RowTest factors (graph7 100) j100 w100) 0 16 := by
  apply region_ok
  decide +kernel

theorem valid100b16 : Region (RowTest factors (graph7 100) j100 w100) 16 80 := by
  apply region_ok
  decide +kernel

theorem valid100b80 : Region (RowTest factors (graph7 100) j100 w100) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid100 : Region (RowTest factors (graph7 100) j100 w100) 0 128 :=
  (region_join valid100b0 (region_join valid100b16 valid100b80))

theorem valid101b0 : Region (RowTest factors (graph7 101) j101 w101) 0 64 := by
  apply region_ok
  decide +kernel

theorem valid101b64 : Region (RowTest factors (graph7 101) j101 w101) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid101 : Region (RowTest factors (graph7 101) j101 w101) 0 128 :=
  (region_join valid101b0 valid101b64)


end Erdos23.N5.Tower.Data
