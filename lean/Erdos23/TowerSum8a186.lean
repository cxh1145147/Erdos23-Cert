import Erdos23.TowerRates8

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem check8a186b186 : Region (allAt 256 finalTest) 186 187 := by
  apply region_ok
  decide +kernel

theorem check8a186b187 : Region (allAt 256 finalTest) 187 188 := by
  apply region_ok
  decide +kernel

theorem check8a186b188 : Region (allAt 256 finalTest) 188 189 := by
  apply region_ok
  decide +kernel

theorem check8a186b189 : Region (allAt 256 finalTest) 189 190 := by
  apply region_ok
  decide +kernel

theorem check8a186b190 : Region (allAt 256 finalTest) 190 191 := by
  apply region_ok
  decide +kernel

theorem check8a186b191 : Region (allAt 256 finalTest) 191 192 := by
  apply region_ok
  decide +kernel

theorem check8a186b192 : Region (allAt 256 finalTest) 192 193 := by
  apply region_ok
  decide +kernel

theorem check8a186b193 : Region (allAt 256 finalTest) 193 194 := by
  apply region_ok
  decide +kernel

theorem check8a186b194 : Region (allAt 256 finalTest) 194 195 := by
  apply region_ok
  decide +kernel

theorem check8a186b195 : Region (allAt 256 finalTest) 195 196 := by
  apply region_ok
  decide +kernel

theorem check8a186b196 : Region (allAt 256 finalTest) 196 197 := by
  apply region_ok
  decide +kernel

theorem check8a186b197 : Region (allAt 256 finalTest) 197 198 := by
  apply region_ok
  decide +kernel

theorem check8a186b198 : Region (allAt 256 finalTest) 198 199 := by
  apply region_ok
  decide +kernel

theorem check8a186b199 : Region (allAt 256 finalTest) 199 200 := by
  apply region_ok
  decide +kernel

theorem check8a186b200 : Region (allAt 256 finalTest) 200 201 := by
  apply region_ok
  decide +kernel

theorem check8a186 : Region (allAt 256 finalTest) 186 201 :=
  (region_join (region_join (region_join check8a186b186 (region_join check8a186b187 check8a186b188)) (region_join (region_join check8a186b189 check8a186b190) (region_join check8a186b191 check8a186b192))) (region_join (region_join (region_join check8a186b193 check8a186b194) (region_join check8a186b195 check8a186b196)) (region_join (region_join check8a186b197 check8a186b198) (region_join check8a186b199 check8a186b200))))


end Erdos23.N5.Tower.Data
