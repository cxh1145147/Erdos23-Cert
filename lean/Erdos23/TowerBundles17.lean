import Erdos23.TowerRows17

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid3b0 : Region (RowTest factors (graph7 3) j3 w3) 0 17 := by
  apply region_ok
  decide +kernel

theorem valid3b17 : Region (RowTest factors (graph7 3) j3 w3) 17 34 := by
  apply region_ok
  decide +kernel

theorem valid3b34 : Region (RowTest factors (graph7 3) j3 w3) 34 51 := by
  apply region_ok
  decide +kernel

theorem valid3b51 : Region (RowTest factors (graph7 3) j3 w3) 51 96 := by
  apply region_ok
  decide +kernel

theorem valid3b96 : Region (RowTest factors (graph7 3) j3 w3) 96 128 := by
  apply region_ok
  decide +kernel

theorem valid3 : Region (RowTest factors (graph7 3) j3 w3) 0 128 :=
  (region_join (region_join valid3b0 valid3b17) (region_join valid3b34 (region_join valid3b51 valid3b96)))

theorem valid14b0 : Region (RowTest factors (graph7 14) j14 w14) 0 20 := by
  apply region_ok
  decide +kernel

theorem valid14b20 : Region (RowTest factors (graph7 14) j14 w14) 20 48 := by
  apply region_ok
  decide +kernel

theorem valid14b48 : Region (RowTest factors (graph7 14) j14 w14) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid14 : Region (RowTest factors (graph7 14) j14 w14) 0 128 :=
  (region_join valid14b0 (region_join valid14b20 valid14b48))

theorem valid26b0 : Region (RowTest factors (graph7 26) j26 w26) 0 48 := by
  apply region_ok
  decide +kernel

theorem valid26b48 : Region (RowTest factors (graph7 26) j26 w26) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid26 : Region (RowTest factors (graph7 26) j26 w26) 0 128 :=
  (region_join valid26b0 valid26b48)

theorem valid63b0 : Region (RowTest factors (graph7 63) j63 w63) 0 8 := by
  apply region_ok
  decide +kernel

theorem valid63b8 : Region (RowTest factors (graph7 63) j63 w63) 8 16 := by
  apply region_ok
  decide +kernel

theorem valid63b16 : Region (RowTest factors (graph7 63) j63 w63) 16 32 := by
  apply region_ok
  decide +kernel

theorem valid63b32 : Region (RowTest factors (graph7 63) j63 w63) 32 128 := by
  apply region_ok
  decide +kernel

theorem valid63 : Region (RowTest factors (graph7 63) j63 w63) 0 128 :=
  (region_join (region_join valid63b0 valid63b8) (region_join valid63b16 valid63b32))

theorem valid85b0 : Region (RowTest factors (graph7 85) j85 w85) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid85 : Region (RowTest factors (graph7 85) j85 w85) 0 128 :=
  valid85b0


end Erdos23.N5.Tower.Data
