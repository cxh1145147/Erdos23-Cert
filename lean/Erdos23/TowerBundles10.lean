import Erdos23.TowerRows10

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid25b0 : Region (RowTest factors (graph7 25) j25 w25) 0 20 := by
  apply region_ok
  decide +kernel

theorem valid25b20 : Region (RowTest factors (graph7 25) j25 w25) 20 64 := by
  apply region_ok
  decide +kernel

theorem valid25b64 : Region (RowTest factors (graph7 25) j25 w25) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid25 : Region (RowTest factors (graph7 25) j25 w25) 0 128 :=
  (region_join valid25b0 (region_join valid25b20 valid25b64))

theorem valid41b0 : Region (RowTest factors (graph7 41) j41 w41) 0 12 := by
  apply region_ok
  decide +kernel

theorem valid41b12 : Region (RowTest factors (graph7 41) j41 w41) 12 32 := by
  apply region_ok
  decide +kernel

theorem valid41b32 : Region (RowTest factors (graph7 41) j41 w41) 32 64 := by
  apply region_ok
  decide +kernel

theorem valid41b64 : Region (RowTest factors (graph7 41) j41 w41) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid41 : Region (RowTest factors (graph7 41) j41 w41) 0 128 :=
  (region_join (region_join valid41b0 valid41b12) (region_join valid41b32 valid41b64))

theorem valid71b0 : Region (RowTest factors (graph7 71) j71 w71) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid71 : Region (RowTest factors (graph7 71) j71 w71) 0 128 :=
  valid71b0

theorem valid75b0 : Region (RowTest factors (graph7 75) j75 w75) 0 5 := by
  apply region_ok
  decide +kernel

theorem valid75b5 : Region (RowTest factors (graph7 75) j75 w75) 5 10 := by
  apply region_ok
  decide +kernel

theorem valid75b10 : Region (RowTest factors (graph7 75) j75 w75) 10 15 := by
  apply region_ok
  decide +kernel

theorem valid75b15 : Region (RowTest factors (graph7 75) j75 w75) 15 32 := by
  apply region_ok
  decide +kernel

theorem valid75b32 : Region (RowTest factors (graph7 75) j75 w75) 32 56 := by
  apply region_ok
  decide +kernel

theorem valid75b56 : Region (RowTest factors (graph7 75) j75 w75) 56 96 := by
  apply region_ok
  decide +kernel

theorem valid75b96 : Region (RowTest factors (graph7 75) j75 w75) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid75 : Region (RowTest factors (graph7 75) j75 w75) 0 128 :=
  (region_join (region_join valid75b0 (region_join valid75b5 valid75b10)) (region_join (region_join valid75b15 valid75b32) (region_join valid75b56 valid75b96)))

theorem valid105b0 : Region (RowTest factors (graph7 105) j105 w105) 0 48 := by
  apply region_ok
  decide +kernel

theorem valid105b48 : Region (RowTest factors (graph7 105) j105 w105) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid105 : Region (RowTest factors (graph7 105) j105 w105) 0 128 :=
  (region_join valid105b0 valid105b48)


end Erdos23.N5.Tower.Data
