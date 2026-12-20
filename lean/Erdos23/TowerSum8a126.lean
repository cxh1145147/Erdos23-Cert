import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a126b126 : Region (allAt 256 finalTest) 126 127 := by
  apply region_ok
  decide +kernel

theorem check8a126b127 : Region (allAt 256 finalTest) 127 128 := by
  apply region_ok
  decide +kernel

theorem check8a126b128 : Region (allAt 256 finalTest) 128 129 := by
  apply region_ok
  decide +kernel

theorem check8a126b129 : Region (allAt 256 finalTest) 129 130 := by
  apply region_ok
  decide +kernel

theorem check8a126b130 : Region (allAt 256 finalTest) 130 131 := by
  apply region_ok
  decide +kernel

theorem check8a126b131 : Region (allAt 256 finalTest) 131 132 := by
  apply region_ok
  decide +kernel

theorem check8a126b132 : Region (allAt 256 finalTest) 132 133 := by
  apply region_ok
  decide +kernel

theorem check8a126b133 : Region (allAt 256 finalTest) 133 134 := by
  apply region_ok
  decide +kernel

theorem check8a126b134 : Region (allAt 256 finalTest) 134 135 := by
  apply region_ok
  decide +kernel

theorem check8a126 : Region (allAt 256 finalTest) 126 135 :=
  (region_join (region_join (region_join check8a126b126 check8a126b127) (region_join check8a126b128 check8a126b129)) (region_join (region_join check8a126b130 check8a126b131) (region_join check8a126b132 (region_join check8a126b133 check8a126b134))))


end Erdos23.N5.Tower.Data
