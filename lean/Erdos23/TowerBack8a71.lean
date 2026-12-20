import Erdos23.TowerIndex8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back8a71b71 : Region (r8.backward) 71 79 := by
  apply region_ok
  decide +kernel

theorem back8a71b79 : Region (r8.backward) 79 85 := by
  apply region_ok
  decide +kernel

theorem back8a71b85 : Region (r8.backward) 85 93 := by
  apply region_ok
  decide +kernel

theorem back8a71b93 : Region (r8.backward) 93 100 := by
  apply region_ok
  decide +kernel

theorem back8a71b100 : Region (r8.backward) 100 110 := by
  apply region_ok
  decide +kernel

theorem back8a71b110 : Region (r8.backward) 110 119 := by
  apply region_ok
  decide +kernel

theorem back8a71b119 : Region (r8.backward) 119 132 := by
  apply region_ok
  decide +kernel

theorem back8a71b132 : Region (r8.backward) 132 138 := by
  apply region_ok
  decide +kernel

theorem back8a71b138 : Region (r8.backward) 138 145 := by
  apply region_ok
  decide +kernel

theorem back8a71b145 : Region (r8.backward) 145 152 := by
  apply region_ok
  decide +kernel

theorem back8a71b152 : Region (r8.backward) 152 155 := by
  apply region_ok
  decide +kernel

theorem back8a71 : Region (r8.backward) 71 155 :=
  (region_join (region_join (region_join back8a71b71 back8a71b79) (region_join back8a71b85 (region_join back8a71b93 back8a71b100))) (region_join (region_join back8a71b110 (region_join back8a71b119 back8a71b132)) (region_join back8a71b138 (region_join back8a71b145 back8a71b152))))


end Erdos23.N5.Tower.Data
