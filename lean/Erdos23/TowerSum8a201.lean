import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a201b201 : Region (allAt 256 finalTest) 201 202 := by
  apply region_ok
  decide +kernel

theorem check8a201b202 : Region (allAt 256 finalTest) 202 203 := by
  apply region_ok
  decide +kernel

theorem check8a201b203 : Region (allAt 256 finalTest) 203 204 := by
  apply region_ok
  decide +kernel

theorem check8a201b204 : Region (allAt 256 finalTest) 204 205 := by
  apply region_ok
  decide +kernel

theorem check8a201b205 : Region (allAt 256 finalTest) 205 206 := by
  apply region_ok
  decide +kernel

theorem check8a201b206 : Region (allAt 256 finalTest) 206 207 := by
  apply region_ok
  decide +kernel

theorem check8a201b207 : Region (allAt 256 finalTest) 207 208 := by
  apply region_ok
  decide +kernel

theorem check8a201b208 : Region (allAt 256 finalTest) 208 209 := by
  apply region_ok
  decide +kernel

theorem check8a201b209 : Region (allAt 256 finalTest) 209 210 := by
  apply region_ok
  decide +kernel

theorem check8a201b210 : Region (allAt 256 finalTest) 210 211 := by
  apply region_ok
  decide +kernel

theorem check8a201b211 : Region (allAt 256 finalTest) 211 212 := by
  apply region_ok
  decide +kernel

theorem check8a201b212 : Region (allAt 256 finalTest) 212 213 := by
  apply region_ok
  decide +kernel

theorem check8a201b213 : Region (allAt 256 finalTest) 213 214 := by
  apply region_ok
  decide +kernel

theorem check8a201 : Region (allAt 256 finalTest) 201 214 :=
  (region_join (region_join (region_join check8a201b201 (region_join check8a201b202 check8a201b203)) (region_join check8a201b204 (region_join check8a201b205 check8a201b206))) (region_join (region_join check8a201b207 (region_join check8a201b208 check8a201b209)) (region_join (region_join check8a201b210 check8a201b211) (region_join check8a201b212 check8a201b213))))


end Erdos23.N5.Tower.Data
