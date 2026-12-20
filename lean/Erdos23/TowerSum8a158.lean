import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a158b158 : Region (allAt 256 finalTest) 158 159 := by
  apply region_ok
  decide +kernel

theorem check8a158b159 : Region (allAt 256 finalTest) 159 160 := by
  apply region_ok
  decide +kernel

theorem check8a158b160 : Region (allAt 256 finalTest) 160 161 := by
  apply region_ok
  decide +kernel

theorem check8a158b161 : Region (allAt 256 finalTest) 161 162 := by
  apply region_ok
  decide +kernel

theorem check8a158b162 : Region (allAt 256 finalTest) 162 163 := by
  apply region_ok
  decide +kernel

theorem check8a158b163 : Region (allAt 256 finalTest) 163 164 := by
  apply region_ok
  decide +kernel

theorem check8a158b164 : Region (allAt 256 finalTest) 164 165 := by
  apply region_ok
  decide +kernel

theorem check8a158b165 : Region (allAt 256 finalTest) 165 166 := by
  apply region_ok
  decide +kernel

theorem check8a158b166 : Region (allAt 256 finalTest) 166 167 := by
  apply region_ok
  decide +kernel

theorem check8a158b167 : Region (allAt 256 finalTest) 167 168 := by
  apply region_ok
  decide +kernel

theorem check8a158 : Region (allAt 256 finalTest) 158 168 :=
  (region_join (region_join (region_join check8a158b158 check8a158b159) (region_join check8a158b160 (region_join check8a158b161 check8a158b162))) (region_join (region_join check8a158b163 check8a158b164) (region_join check8a158b165 (region_join check8a158b166 check8a158b167))))


end Erdos23.N5.Tower.Data
