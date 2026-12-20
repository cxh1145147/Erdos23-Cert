import Erdos23.TowerRows19

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid11b0 : Region (RowTest factors (graph7 11) j11 w11) 0 12 := by
  apply region_ok
  decide +kernel

theorem valid11b12 : Region (RowTest factors (graph7 11) j11 w11) 12 24 := by
  apply region_ok
  decide +kernel

theorem valid11b24 : Region (RowTest factors (graph7 11) j11 w11) 24 40 := by
  apply region_ok
  decide +kernel

theorem valid11b40 : Region (RowTest factors (graph7 11) j11 w11) 40 64 := by
  apply region_ok
  decide +kernel

theorem valid11b64 : Region (RowTest factors (graph7 11) j11 w11) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid11 : Region (RowTest factors (graph7 11) j11 w11) 0 128 :=
  (region_join (region_join valid11b0 valid11b12) (region_join valid11b24 (region_join valid11b40 valid11b64)))

theorem valid28b0 : Region (RowTest factors (graph7 28) j28 w28) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid28b10 : Region (RowTest factors (graph7 28) j28 w28) 10 20 := by
  apply region_ok
  decide +kernel

theorem valid28b20 : Region (RowTest factors (graph7 28) j28 w28) 20 30 := by
  apply region_ok
  decide +kernel

theorem valid28b30 : Region (RowTest factors (graph7 28) j28 w28) 30 128 := by
  apply region_ok
  decide +kernel

theorem valid28 : Region (RowTest factors (graph7 28) j28 w28) 0 128 :=
  (region_join (region_join valid28b0 valid28b10) (region_join valid28b20 valid28b30))

theorem valid57b0 : Region (RowTest factors (graph7 57) j57 w57) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid57b14 : Region (RowTest factors (graph7 57) j57 w57) 14 64 := by
  apply region_ok
  decide +kernel

theorem valid57b64 : Region (RowTest factors (graph7 57) j57 w57) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid57 : Region (RowTest factors (graph7 57) j57 w57) 0 128 :=
  (region_join valid57b0 (region_join valid57b14 valid57b64))

theorem valid64b0 : Region (RowTest factors (graph7 64) j64 w64) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid64 : Region (RowTest factors (graph7 64) j64 w64) 0 128 :=
  valid64b0

theorem valid95b0 : Region (RowTest factors (graph7 95) j95 w95) 0 15 := by
  apply region_ok
  decide +kernel

theorem valid95b15 : Region (RowTest factors (graph7 95) j95 w95) 15 128 := by
  apply region_ok
  decide +kernel

theorem valid95 : Region (RowTest factors (graph7 95) j95 w95) 0 128 :=
  (region_join valid95b0 valid95b15)


end Erdos23.N5.Tower.Data
