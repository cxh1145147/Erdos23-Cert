import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a949b949 : Region (r9.backward) 949 954 := by
  apply region_ok
  decide +kernel

theorem back9a949b954 : Region (r9.backward) 954 959 := by
  apply region_ok
  decide +kernel

theorem back9a949b959 : Region (r9.backward) 959 968 := by
  apply region_ok
  decide +kernel

theorem back9a949b968 : Region (r9.backward) 968 975 := by
  apply region_ok
  decide +kernel

theorem back9a949b975 : Region (r9.backward) 975 983 := by
  apply region_ok
  decide +kernel

theorem back9a949b983 : Region (r9.backward) 983 989 := by
  apply region_ok
  decide +kernel

theorem back9a949b989 : Region (r9.backward) 989 996 := by
  apply region_ok
  decide +kernel

theorem back9a949b996 : Region (r9.backward) 996 1005 := by
  apply region_ok
  decide +kernel

theorem back9a949b1005 : Region (r9.backward) 1005 1012 := by
  apply region_ok
  decide +kernel

theorem back9a949b1012 : Region (r9.backward) 1012 1020 := by
  apply region_ok
  decide +kernel

theorem back9a949b1020 : Region (r9.backward) 1020 1025 := by
  apply region_ok
  decide +kernel

theorem back9a949 : Region (r9.backward) 949 1025 :=
  (region_join (region_join (region_join back9a949b949 back9a949b954) (region_join back9a949b959 (region_join back9a949b968 back9a949b975))) (region_join (region_join back9a949b983 (region_join back9a949b989 back9a949b996)) (region_join back9a949b1005 (region_join back9a949b1012 back9a949b1020))))


end Erdos23.N5.Tower.Data
