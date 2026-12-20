import Erdos23.TowerRows03

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid12b0 : Region (RowTest factors (graph7 12) j12 w12) 0 6 := by
  apply region_ok
  decide +kernel

theorem valid12b6 : Region (RowTest factors (graph7 12) j12 w12) 6 12 := by
  apply region_ok
  decide +kernel

theorem valid12b12 : Region (RowTest factors (graph7 12) j12 w12) 12 18 := by
  apply region_ok
  decide +kernel

theorem valid12b18 : Region (RowTest factors (graph7 12) j12 w12) 18 24 := by
  apply region_ok
  decide +kernel

theorem valid12b24 : Region (RowTest factors (graph7 12) j12 w12) 24 30 := by
  apply region_ok
  decide +kernel

theorem valid12b30 : Region (RowTest factors (graph7 12) j12 w12) 30 40 := by
  apply region_ok
  decide +kernel

theorem valid12b40 : Region (RowTest factors (graph7 12) j12 w12) 40 52 := by
  apply region_ok
  decide +kernel

theorem valid12b52 : Region (RowTest factors (graph7 12) j12 w12) 52 64 := by
  apply region_ok
  decide +kernel

theorem valid12b64 : Region (RowTest factors (graph7 12) j12 w12) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid12 : Region (RowTest factors (graph7 12) j12 w12) 0 128 :=
  (region_join (region_join (region_join valid12b0 valid12b6) (region_join valid12b12 valid12b18)) (region_join (region_join valid12b24 valid12b30) (region_join valid12b40 (region_join valid12b52 valid12b64))))

theorem valid44b0 : Region (RowTest factors (graph7 44) j44 w44) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid44b14 : Region (RowTest factors (graph7 44) j44 w44) 14 48 := by
  apply region_ok
  decide +kernel

theorem valid44b48 : Region (RowTest factors (graph7 44) j44 w44) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid44 : Region (RowTest factors (graph7 44) j44 w44) 0 128 :=
  (region_join valid44b0 (region_join valid44b14 valid44b48))

theorem valid86b0 : Region (RowTest factors (graph7 86) j86 w86) 0 16 := by
  apply region_ok
  decide +kernel

theorem valid86b16 : Region (RowTest factors (graph7 86) j86 w86) 16 128 := by
  apply region_ok
  decide +kernel

theorem valid86 : Region (RowTest factors (graph7 86) j86 w86) 0 128 :=
  (region_join valid86b0 valid86b16)

theorem valid96b0 : Region (RowTest factors (graph7 96) j96 w96) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid96 : Region (RowTest factors (graph7 96) j96 w96) 0 128 :=
  valid96b0


end Erdos23.N5.Tower.Data
