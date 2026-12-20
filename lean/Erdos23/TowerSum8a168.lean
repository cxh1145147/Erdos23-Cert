import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a168b168 : Region (allAt 256 finalTest) 168 169 := by
  apply region_ok
  decide +kernel

theorem check8a168b169 : Region (allAt 256 finalTest) 169 170 := by
  apply region_ok
  decide +kernel

theorem check8a168b170 : Region (allAt 256 finalTest) 170 171 := by
  apply region_ok
  decide +kernel

theorem check8a168b171 : Region (allAt 256 finalTest) 171 172 := by
  apply region_ok
  decide +kernel

theorem check8a168b172 : Region (allAt 256 finalTest) 172 173 := by
  apply region_ok
  decide +kernel

theorem check8a168b173 : Region (allAt 256 finalTest) 173 174 := by
  apply region_ok
  decide +kernel

theorem check8a168b174 : Region (allAt 256 finalTest) 174 175 := by
  apply region_ok
  decide +kernel

theorem check8a168b175 : Region (allAt 256 finalTest) 175 176 := by
  apply region_ok
  decide +kernel

theorem check8a168 : Region (allAt 256 finalTest) 168 176 :=
  (region_join (region_join (region_join check8a168b168 check8a168b169) (region_join check8a168b170 check8a168b171)) (region_join (region_join check8a168b172 check8a168b173) (region_join check8a168b174 check8a168b175)))


end Erdos23.N5.Tower.Data
