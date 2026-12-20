import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a869b869 : Region (r9.backward) 869 876 := by
  apply region_ok
  decide +kernel

theorem back9a869b876 : Region (r9.backward) 876 885 := by
  apply region_ok
  decide +kernel

theorem back9a869b885 : Region (r9.backward) 885 896 := by
  apply region_ok
  decide +kernel

theorem back9a869b896 : Region (r9.backward) 896 905 := by
  apply region_ok
  decide +kernel

theorem back9a869b905 : Region (r9.backward) 905 913 := by
  apply region_ok
  decide +kernel

theorem back9a869b913 : Region (r9.backward) 913 919 := by
  apply region_ok
  decide +kernel

theorem back9a869b919 : Region (r9.backward) 919 925 := by
  apply region_ok
  decide +kernel

theorem back9a869b925 : Region (r9.backward) 925 931 := by
  apply region_ok
  decide +kernel

theorem back9a869b931 : Region (r9.backward) 931 937 := by
  apply region_ok
  decide +kernel

theorem back9a869b937 : Region (r9.backward) 937 944 := by
  apply region_ok
  decide +kernel

theorem back9a869b944 : Region (r9.backward) 944 949 := by
  apply region_ok
  decide +kernel

theorem back9a869 : Region (r9.backward) 869 949 :=
  (region_join (region_join (region_join back9a869b869 back9a869b876) (region_join back9a869b885 (region_join back9a869b896 back9a869b905))) (region_join (region_join back9a869b913 (region_join back9a869b919 back9a869b925)) (region_join back9a869b931 (region_join back9a869b937 back9a869b944))))


end Erdos23.N5.Tower.Data
