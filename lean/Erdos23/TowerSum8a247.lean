import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a247b247 : Region (allAt 256 finalTest) 247 248 := by
  apply region_ok
  decide +kernel

theorem check8a247b248 : Region (allAt 256 finalTest) 248 249 := by
  apply region_ok
  decide +kernel

theorem check8a247b249 : Region (allAt 256 finalTest) 249 250 := by
  apply region_ok
  decide +kernel

theorem check8a247b250 : Region (allAt 256 finalTest) 250 251 := by
  apply region_ok
  decide +kernel

theorem check8a247b251 : Region (allAt 256 finalTest) 251 252 := by
  apply region_ok
  decide +kernel

theorem check8a247b252 : Region (allAt 256 finalTest) 252 253 := by
  apply region_ok
  decide +kernel

theorem check8a247b253 : Region (allAt 256 finalTest) 253 254 := by
  apply region_ok
  decide +kernel

theorem check8a247b254 : Region (allAt 256 finalTest) 254 255 := by
  apply region_ok
  decide +kernel

theorem check8a247b255 : Region (allAt 256 finalTest) 255 256 := by
  apply region_ok
  decide +kernel

theorem check8a247b256 : Region (allAt 256 finalTest) 256 257 := by
  apply region_ok
  decide +kernel

theorem check8a247 : Region (allAt 256 finalTest) 247 257 :=
  (region_join (region_join (region_join check8a247b247 check8a247b248) (region_join check8a247b249 (region_join check8a247b250 check8a247b251))) (region_join (region_join check8a247b252 check8a247b253) (region_join check8a247b254 (region_join check8a247b255 check8a247b256))))


end Erdos23.N5.Tower.Data
