import Erdos23.TowerRows11

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid21b0 : Region (RowTest factors (graph7 21) j21 w21) 0 20 := by
  apply region_ok
  decide +kernel

theorem valid21b20 : Region (RowTest factors (graph7 21) j21 w21) 20 64 := by
  apply region_ok
  decide +kernel

theorem valid21b64 : Region (RowTest factors (graph7 21) j21 w21) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid21 : Region (RowTest factors (graph7 21) j21 w21) 0 128 :=
  (region_join valid21b0 (region_join valid21b20 valid21b64))

theorem valid42b0 : Region (RowTest factors (graph7 42) j42 w42) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid42b7 : Region (RowTest factors (graph7 42) j42 w42) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid42b14 : Region (RowTest factors (graph7 42) j42 w42) 14 26 := by
  apply region_ok
  decide +kernel

theorem valid42b26 : Region (RowTest factors (graph7 42) j42 w42) 26 48 := by
  apply region_ok
  decide +kernel

theorem valid42b48 : Region (RowTest factors (graph7 42) j42 w42) 48 73 := by
  apply region_ok
  decide +kernel

theorem valid42b73 : Region (RowTest factors (graph7 42) j42 w42) 73 128 := by
  apply region_ok
  decide +kernel

theorem valid42 : Region (RowTest factors (graph7 42) j42 w42) 0 128 :=
  (region_join (region_join valid42b0 (region_join valid42b7 valid42b14)) (region_join valid42b26 (region_join valid42b48 valid42b73)))

theorem valid79b0 : Region (RowTest factors (graph7 79) j79 w79) 0 72 := by
  apply region_ok
  decide +kernel

theorem valid79b72 : Region (RowTest factors (graph7 79) j79 w79) 72 128 := by
  apply region_ok
  decide +kernel

theorem valid79 : Region (RowTest factors (graph7 79) j79 w79) 0 128 :=
  (region_join valid79b0 valid79b72)

theorem valid83b0 : Region (RowTest factors (graph7 83) j83 w83) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid83b8 : Region (RowTest factors (graph7 83) j83 w83) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid83b16 : Region (RowTest factors (graph7 83) j83 w83) 16 64 := by
  apply region_ok
  decide +kernel

theorem valid83b64 : Region (RowTest factors (graph7 83) j83 w83) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid83 : Region (RowTest factors (graph7 83) j83 w83) 0 128 :=
  (region_join (region_join valid83b0 valid83b8) (region_join valid83b16 valid83b64))

theorem valid93b0 : Region (RowTest factors (graph7 93) j93 w93) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid93 : Region (RowTest factors (graph7 93) j93 w93) 0 128 :=
  valid93b0


end Erdos23.N5.Tower.Data
