import Erdos23.TowerRates7

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem start7b0 : Region (allAt 128 validStart) 0 4 := by
  apply region_ok
  decide +kernel

theorem start7b4 : Region (allAt 128 validStart) 4 8 := by
  apply region_ok
  decide +kernel

theorem start7b8 : Region (allAt 128 validStart) 8 12 := by
  apply region_ok
  decide +kernel

theorem start7b12 : Region (allAt 128 validStart) 12 16 := by
  apply region_ok
  decide +kernel

theorem start7b16 : Region (allAt 128 validStart) 16 20 := by
  apply region_ok
  decide +kernel

theorem start7b20 : Region (allAt 128 validStart) 20 24 := by
  apply region_ok
  decide +kernel

theorem start7b24 : Region (allAt 128 validStart) 24 28 := by
  apply region_ok
  decide +kernel

theorem start7b28 : Region (allAt 128 validStart) 28 32 := by
  apply region_ok
  decide +kernel

theorem start7b32 : Region (allAt 128 validStart) 32 36 := by
  apply region_ok
  decide +kernel

theorem start7b36 : Region (allAt 128 validStart) 36 40 := by
  apply region_ok
  decide +kernel

theorem start7b40 : Region (allAt 128 validStart) 40 44 := by
  apply region_ok
  decide +kernel

theorem start7b44 : Region (allAt 128 validStart) 44 48 := by
  apply region_ok
  decide +kernel

theorem start7b48 : Region (allAt 128 validStart) 48 52 := by
  apply region_ok
  decide +kernel

theorem start7b52 : Region (allAt 128 validStart) 52 56 := by
  apply region_ok
  decide +kernel

theorem start7b56 : Region (allAt 128 validStart) 56 60 := by
  apply region_ok
  decide +kernel

theorem start7b60 : Region (allAt 128 validStart) 60 64 := by
  apply region_ok
  decide +kernel

theorem start7b64 : Region (allAt 128 validStart) 64 68 := by
  apply region_ok
  decide +kernel

theorem start7b68 : Region (allAt 128 validStart) 68 72 := by
  apply region_ok
  decide +kernel

theorem start7b72 : Region (allAt 128 validStart) 72 76 := by
  apply region_ok
  decide +kernel

theorem start7b76 : Region (allAt 128 validStart) 76 80 := by
  apply region_ok
  decide +kernel

theorem start7b80 : Region (allAt 128 validStart) 80 84 := by
  apply region_ok
  decide +kernel

theorem start7b84 : Region (allAt 128 validStart) 84 88 := by
  apply region_ok
  decide +kernel

theorem start7b88 : Region (allAt 128 validStart) 88 92 := by
  apply region_ok
  decide +kernel

theorem start7b92 : Region (allAt 128 validStart) 92 96 := by
  apply region_ok
  decide +kernel

theorem start7b96 : Region (allAt 128 validStart) 96 100 := by
  apply region_ok
  decide +kernel

theorem start7b100 : Region (allAt 128 validStart) 100 104 := by
  apply region_ok
  decide +kernel

theorem start7b104 : Region (allAt 128 validStart) 104 107 := by
  apply region_ok
  decide +kernel

theorem start7 : Region (allAt 128 validStart) 0 107 :=
  (region_join (region_join (region_join (region_join start7b0 (region_join start7b4 start7b8)) (region_join start7b12 (region_join start7b16 start7b20))) (region_join (region_join start7b24 (region_join start7b28 start7b32)) (region_join (region_join start7b36 start7b40) (region_join start7b44 start7b48)))) (region_join (region_join (region_join start7b52 (region_join start7b56 start7b60)) (region_join (region_join start7b64 start7b68) (region_join start7b72 start7b76))) (region_join (region_join start7b80 (region_join start7b84 start7b88)) (region_join (region_join start7b92 start7b96) (region_join start7b100 start7b104)))))


end Erdos23.N5.Tower.Data
