import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1025b1025 : Region (r9.backward) 1025 1032 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1032 : Region (r9.backward) 1032 1040 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1040 : Region (r9.backward) 1040 1048 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1048 : Region (r9.backward) 1048 1057 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1057 : Region (r9.backward) 1057 1065 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1065 : Region (r9.backward) 1065 1074 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1074 : Region (r9.backward) 1074 1084 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1084 : Region (r9.backward) 1084 1093 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1093 : Region (r9.backward) 1093 1101 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1101 : Region (r9.backward) 1101 1113 := by
  apply region_ok
  decide +kernel

theorem back9a1025b1113 : Region (r9.backward) 1113 1121 := by
  apply region_ok
  decide +kernel

theorem back9a1025 : Region (r9.backward) 1025 1121 :=
  (region_join (region_join (region_join back9a1025b1025 back9a1025b1032) (region_join back9a1025b1040 (region_join back9a1025b1048 back9a1025b1057))) (region_join (region_join back9a1025b1065 (region_join back9a1025b1074 back9a1025b1084)) (region_join back9a1025b1093 (region_join back9a1025b1101 back9a1025b1113))))


end Erdos23.N5.Tower.Data
