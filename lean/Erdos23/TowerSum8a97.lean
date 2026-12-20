import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a97b97 : Region (allAt 256 finalTest) 97 98 := by
  apply region_ok
  decide +kernel

theorem check8a97b98 : Region (allAt 256 finalTest) 98 99 := by
  apply region_ok
  decide +kernel

theorem check8a97b99 : Region (allAt 256 finalTest) 99 100 := by
  apply region_ok
  decide +kernel

theorem check8a97b100 : Region (allAt 256 finalTest) 100 101 := by
  apply region_ok
  decide +kernel

theorem check8a97b101 : Region (allAt 256 finalTest) 101 102 := by
  apply region_ok
  decide +kernel

theorem check8a97b102 : Region (allAt 256 finalTest) 102 103 := by
  apply region_ok
  decide +kernel

theorem check8a97b103 : Region (allAt 256 finalTest) 103 104 := by
  apply region_ok
  decide +kernel

theorem check8a97b104 : Region (allAt 256 finalTest) 104 105 := by
  apply region_ok
  decide +kernel

theorem check8a97 : Region (allAt 256 finalTest) 97 105 :=
  (region_join (region_join (region_join check8a97b97 check8a97b98) (region_join check8a97b99 check8a97b100)) (region_join (region_join check8a97b101 check8a97b102) (region_join check8a97b103 check8a97b104)))


end Erdos23.N5.Tower.Data
