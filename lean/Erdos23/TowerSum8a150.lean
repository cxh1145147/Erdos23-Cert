import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a150b150 : Region (allAt 256 finalTest) 150 151 := by
  apply region_ok
  decide +kernel

theorem check8a150b151 : Region (allAt 256 finalTest) 151 152 := by
  apply region_ok
  decide +kernel

theorem check8a150b152 : Region (allAt 256 finalTest) 152 153 := by
  apply region_ok
  decide +kernel

theorem check8a150b153 : Region (allAt 256 finalTest) 153 154 := by
  apply region_ok
  decide +kernel

theorem check8a150b154 : Region (allAt 256 finalTest) 154 155 := by
  apply region_ok
  decide +kernel

theorem check8a150b155 : Region (allAt 256 finalTest) 155 156 := by
  apply region_ok
  decide +kernel

theorem check8a150b156 : Region (allAt 256 finalTest) 156 157 := by
  apply region_ok
  decide +kernel

theorem check8a150b157 : Region (allAt 256 finalTest) 157 158 := by
  apply region_ok
  decide +kernel

theorem check8a150 : Region (allAt 256 finalTest) 150 158 :=
  (region_join (region_join (region_join check8a150b150 check8a150b151) (region_join check8a150b152 check8a150b153)) (region_join (region_join check8a150b154 check8a150b155) (region_join check8a150b156 check8a150b157)))


end Erdos23.N5.Tower.Data
