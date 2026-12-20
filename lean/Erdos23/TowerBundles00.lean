import Erdos23.TowerRows00

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid10b0 : Region (RowTest factors (graph7 10) j10 w10) 0 4 := by
  apply region_ok
  decide +kernel

theorem valid10b4 : Region (RowTest factors (graph7 10) j10 w10) 4 8 := by
  apply region_ok
  decide +kernel

theorem valid10b8 : Region (RowTest factors (graph7 10) j10 w10) 8 12 := by
  apply region_ok
  decide +kernel

theorem valid10b12 : Region (RowTest factors (graph7 10) j10 w10) 12 16 := by
  apply region_ok
  decide +kernel

theorem valid10b16 : Region (RowTest factors (graph7 10) j10 w10) 16 20 := by
  apply region_ok
  decide +kernel

theorem valid10b20 : Region (RowTest factors (graph7 10) j10 w10) 20 24 := by
  apply region_ok
  decide +kernel

theorem valid10b24 : Region (RowTest factors (graph7 10) j10 w10) 24 28 := by
  apply region_ok
  decide +kernel

theorem valid10b28 : Region (RowTest factors (graph7 10) j10 w10) 28 32 := by
  apply region_ok
  decide +kernel

theorem valid10b32 : Region (RowTest factors (graph7 10) j10 w10) 32 40 := by
  apply region_ok
  decide +kernel

theorem valid10b40 : Region (RowTest factors (graph7 10) j10 w10) 40 48 := by
  apply region_ok
  decide +kernel

theorem valid10b48 : Region (RowTest factors (graph7 10) j10 w10) 48 56 := by
  apply region_ok
  decide +kernel

theorem valid10b56 : Region (RowTest factors (graph7 10) j10 w10) 56 64 := by
  apply region_ok
  decide +kernel

theorem valid10b64 : Region (RowTest factors (graph7 10) j10 w10) 64 96 := by
  apply region_ok
  decide +kernel

theorem valid10b96 : Region (RowTest factors (graph7 10) j10 w10) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid10 : Region (RowTest factors (graph7 10) j10 w10) 0 128 :=
  (region_join (region_join (region_join valid10b0 (region_join valid10b4 valid10b8)) (region_join (region_join valid10b12 valid10b16) (region_join valid10b20 valid10b24))) (region_join (region_join valid10b28 (region_join valid10b32 valid10b40)) (region_join (region_join valid10b48 valid10b56) (region_join valid10b64 valid10b96))))

theorem valid51b0 : Region (RowTest factors (graph7 51) j51 w51) 0 112 := by
  apply region_ok
  decide +kernel

theorem valid51b112 : Region (RowTest factors (graph7 51) j51 w51) 112 128 := by
  apply region_ok
  decide +kernel

theorem valid51 : Region (RowTest factors (graph7 51) j51 w51) 0 128 :=
  (region_join valid51b0 valid51b112)


end Erdos23.N5.Tower.Data
