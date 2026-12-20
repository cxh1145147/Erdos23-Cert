import Erdos23.TowerRows23

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid35b0 : Region (RowTest factors (graph7 35) j35 w35) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid35 : Region (RowTest factors (graph7 35) j35 w35) 0 128 :=
  valid35b0

theorem valid45b0 : Region (RowTest factors (graph7 45) j45 w45) 0 9 := by
  apply region_ok
  decide +kernel

theorem valid45b9 : Region (RowTest factors (graph7 45) j45 w45) 9 20 := by
  apply region_ok
  decide +kernel

theorem valid45b20 : Region (RowTest factors (graph7 45) j45 w45) 20 44 := by
  apply region_ok
  decide +kernel

theorem valid45b44 : Region (RowTest factors (graph7 45) j45 w45) 44 96 := by
  apply region_ok
  decide +kernel

theorem valid45b96 : Region (RowTest factors (graph7 45) j45 w45) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid45 : Region (RowTest factors (graph7 45) j45 w45) 0 128 :=
  (region_join (region_join valid45b0 valid45b9) (region_join valid45b20 (region_join valid45b44 valid45b96)))

theorem valid47b0 : Region (RowTest factors (graph7 47) j47 w47) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid47b8 : Region (RowTest factors (graph7 47) j47 w47) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid47b16 : Region (RowTest factors (graph7 47) j47 w47) 16 32 := by
  apply region_ok
  decide +kernel

theorem valid47b32 : Region (RowTest factors (graph7 47) j47 w47) 32 64 := by
  apply region_ok
  decide +kernel

theorem valid47b64 : Region (RowTest factors (graph7 47) j47 w47) 64 128 := by
  apply region_ok
  decide +kernel

theorem valid47 : Region (RowTest factors (graph7 47) j47 w47) 0 128 :=
  (region_join (region_join valid47b0 valid47b8) (region_join valid47b16 (region_join valid47b32 valid47b64)))

theorem valid55b0 : Region (RowTest factors (graph7 55) j55 w55) 0 14 := by
  apply region_ok
  decide +kernel

theorem valid55b14 : Region (RowTest factors (graph7 55) j55 w55) 14 48 := by
  apply region_ok
  decide +kernel

theorem valid55b48 : Region (RowTest factors (graph7 55) j55 w55) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid55 : Region (RowTest factors (graph7 55) j55 w55) 0 128 :=
  (region_join valid55b0 (region_join valid55b14 valid55b48))

theorem valid69b0 : Region (RowTest factors (graph7 69) j69 w69) 0 28 := by
  apply region_ok
  decide +kernel

theorem valid69b28 : Region (RowTest factors (graph7 69) j69 w69) 28 128 := by
  apply region_ok
  decide +kernel

theorem valid69 : Region (RowTest factors (graph7 69) j69 w69) 0 128 :=
  (region_join valid69b0 valid69b28)


end Erdos23.N5.Tower.Data
