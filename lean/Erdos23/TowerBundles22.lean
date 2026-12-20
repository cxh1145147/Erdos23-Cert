import Erdos23.TowerRows22

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid22b0 : Region (RowTest factors (graph7 22) j22 w22) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid22b10 : Region (RowTest factors (graph7 22) j22 w22) 10 20 := by
  apply region_ok
  decide +kernel

theorem valid22b20 : Region (RowTest factors (graph7 22) j22 w22) 20 30 := by
  apply region_ok
  decide +kernel

theorem valid22b30 : Region (RowTest factors (graph7 22) j22 w22) 30 64 := by
  apply region_ok
  decide +kernel

theorem valid22b64 : Region (RowTest factors (graph7 22) j22 w22) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid22 : Region (RowTest factors (graph7 22) j22 w22) 0 128 :=
  (region_join (region_join valid22b0 valid22b10) (region_join valid22b20 (region_join valid22b30 valid22b64)))

theorem valid31b0 : Region (RowTest factors (graph7 31) j31 w31) 0 15 := by
  apply region_ok
  decide +kernel

theorem valid31b15 : Region (RowTest factors (graph7 31) j31 w31) 15 30 := by
  apply region_ok
  decide +kernel

theorem valid31b30 : Region (RowTest factors (graph7 31) j31 w31) 30 128 := by
  apply region_ok
  decide +kernel

theorem valid31 : Region (RowTest factors (graph7 31) j31 w31) 0 128 :=
  (region_join valid31b0 (region_join valid31b15 valid31b30))

theorem valid32b0 : Region (RowTest factors (graph7 32) j32 w32) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid32 : Region (RowTest factors (graph7 32) j32 w32) 0 128 :=
  valid32b0

theorem valid34b0 : Region (RowTest factors (graph7 34) j34 w34) 0 25 := by
  apply region_ok
  decide +kernel

theorem valid34b25 : Region (RowTest factors (graph7 34) j34 w34) 25 128 := by
  apply region_ok
  decide +kernel

theorem valid34 : Region (RowTest factors (graph7 34) j34 w34) 0 128 :=
  (region_join valid34b0 valid34b25)

theorem valid49b0 : Region (RowTest factors (graph7 49) j49 w49) 0 9 := by
  apply region_ok
  decide +kernel

theorem valid49b9 : Region (RowTest factors (graph7 49) j49 w49) 9 20 := by
  apply region_ok
  decide +kernel

theorem valid49b20 : Region (RowTest factors (graph7 49) j49 w49) 20 44 := by
  apply region_ok
  decide +kernel

theorem valid49b44 : Region (RowTest factors (graph7 49) j49 w49) 44 96 := by
  apply region_ok
  decide +kernel

theorem valid49b96 : Region (RowTest factors (graph7 49) j49 w49) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid49 : Region (RowTest factors (graph7 49) j49 w49) 0 128 :=
  (region_join (region_join valid49b0 valid49b9) (region_join valid49b20 (region_join valid49b44 valid49b96)))


end Erdos23.N5.Tower.Data
