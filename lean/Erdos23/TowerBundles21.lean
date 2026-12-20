import Erdos23.TowerRows21

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid18b0 : Region (RowTest factors (graph7 18) j18 w18) 0 12 := by
  apply region_ok
  decide +kernel

theorem valid18b12 : Region (RowTest factors (graph7 18) j18 w18) 12 24 := by
  apply region_ok
  decide +kernel

theorem valid18b24 : Region (RowTest factors (graph7 18) j18 w18) 24 48 := by
  apply region_ok
  decide +kernel

theorem valid18b48 : Region (RowTest factors (graph7 18) j18 w18) 48 96 := by
  apply region_ok
  decide +kernel

theorem valid18b96 : Region (RowTest factors (graph7 18) j18 w18) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid18 : Region (RowTest factors (graph7 18) j18 w18) 0 128 :=
  (region_join (region_join valid18b0 valid18b12) (region_join valid18b24 (region_join valid18b48 valid18b96)))

theorem valid56b0 : Region (RowTest factors (graph7 56) j56 w56) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid56b7 : Region (RowTest factors (graph7 56) j56 w56) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid56b14 : Region (RowTest factors (graph7 56) j56 w56) 14 26 := by
  apply region_ok
  decide +kernel

theorem valid56b26 : Region (RowTest factors (graph7 56) j56 w56) 26 48 := by
  apply region_ok
  decide +kernel

theorem valid56b48 : Region (RowTest factors (graph7 56) j56 w56) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid56 : Region (RowTest factors (graph7 56) j56 w56) 0 128 :=
  (region_join (region_join valid56b0 valid56b7) (region_join valid56b14 (region_join valid56b26 valid56b48)))

theorem valid73b0 : Region (RowTest factors (graph7 73) j73 w73) 0 56 := by
  apply region_ok
  decide +kernel

theorem valid73b56 : Region (RowTest factors (graph7 73) j73 w73) 56 128 := by
  apply region_ok
  decide +kernel

theorem valid73 : Region (RowTest factors (graph7 73) j73 w73) 0 128 :=
  (region_join valid73b0 valid73b56)

theorem valid84b0 : Region (RowTest factors (graph7 84) j84 w84) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid84b10 : Region (RowTest factors (graph7 84) j84 w84) 10 32 := by
  apply region_ok
  decide +kernel

theorem valid84b32 : Region (RowTest factors (graph7 84) j84 w84) 32 128 := by
  apply region_ok
  decide +kernel

theorem valid84 : Region (RowTest factors (graph7 84) j84 w84) 0 128 :=
  (region_join valid84b0 (region_join valid84b10 valid84b32))

theorem valid106b0 : Region (RowTest factors (graph7 106) j106 w106) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid106 : Region (RowTest factors (graph7 106) j106 w106) 0 128 :=
  valid106b0


end Erdos23.N5.Tower.Data
