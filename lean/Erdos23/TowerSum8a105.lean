import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a105b105 : Region (allAt 256 finalTest) 105 106 := by
  apply region_ok
  decide +kernel

theorem check8a105b106 : Region (allAt 256 finalTest) 106 107 := by
  apply region_ok
  decide +kernel

theorem check8a105b107 : Region (allAt 256 finalTest) 107 108 := by
  apply region_ok
  decide +kernel

theorem check8a105b108 : Region (allAt 256 finalTest) 108 109 := by
  apply region_ok
  decide +kernel

theorem check8a105b109 : Region (allAt 256 finalTest) 109 110 := by
  apply region_ok
  decide +kernel

theorem check8a105b110 : Region (allAt 256 finalTest) 110 111 := by
  apply region_ok
  decide +kernel

theorem check8a105b111 : Region (allAt 256 finalTest) 111 112 := by
  apply region_ok
  decide +kernel

theorem check8a105b112 : Region (allAt 256 finalTest) 112 113 := by
  apply region_ok
  decide +kernel

theorem check8a105b113 : Region (allAt 256 finalTest) 113 114 := by
  apply region_ok
  decide +kernel

theorem check8a105b114 : Region (allAt 256 finalTest) 114 115 := by
  apply region_ok
  decide +kernel

theorem check8a105 : Region (allAt 256 finalTest) 105 115 :=
  (region_join (region_join (region_join check8a105b105 check8a105b106) (region_join check8a105b107 (region_join check8a105b108 check8a105b109))) (region_join (region_join check8a105b110 check8a105b111) (region_join check8a105b112 (region_join check8a105b113 check8a105b114))))


end Erdos23.N5.Tower.Data
