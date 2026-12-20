import Erdos23.TowerFactors

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem small1 : (factors 1).length ≤ 32 := by decide +kernel

theorem safe1b0 : Region (goodFactorsAt (factors 1)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe1b256 : Region (goodFactorsAt (factors 1)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe1b512 : Region (goodFactorsAt (factors 1)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe1b768 : Region (goodFactorsAt (factors 1)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe1b1024 : Region (goodFactorsAt (factors 1)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe1b1280 : Region (goodFactorsAt (factors 1)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe1b1536 : Region (goodFactorsAt (factors 1)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe1b1792 : Region (goodFactorsAt (factors 1)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe1 : Region (goodFactorsAt (factors 1)) 0 2048 :=
  (region_join (region_join (region_join safe1b0 safe1b256) (region_join safe1b512 safe1b768)) (region_join (region_join safe1b1024 safe1b1280) (region_join safe1b1536 safe1b1792)))

theorem small5 : (factors 5).length ≤ 32 := by decide +kernel

theorem safe5b0 : Region (goodFactorsAt (factors 5)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe5b256 : Region (goodFactorsAt (factors 5)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe5b512 : Region (goodFactorsAt (factors 5)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe5b768 : Region (goodFactorsAt (factors 5)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe5b1024 : Region (goodFactorsAt (factors 5)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe5b1280 : Region (goodFactorsAt (factors 5)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe5b1536 : Region (goodFactorsAt (factors 5)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe5b1792 : Region (goodFactorsAt (factors 5)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe5 : Region (goodFactorsAt (factors 5)) 0 2048 :=
  (region_join (region_join (region_join safe5b0 safe5b256) (region_join safe5b512 safe5b768)) (region_join (region_join safe5b1024 safe5b1280) (region_join safe5b1536 safe5b1792)))

theorem small9 : (factors 9).length ≤ 32 := by decide +kernel

theorem safe9b0 : Region (goodFactorsAt (factors 9)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe9b256 : Region (goodFactorsAt (factors 9)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe9b512 : Region (goodFactorsAt (factors 9)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe9b768 : Region (goodFactorsAt (factors 9)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe9b1024 : Region (goodFactorsAt (factors 9)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe9b1280 : Region (goodFactorsAt (factors 9)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe9b1536 : Region (goodFactorsAt (factors 9)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe9b1792 : Region (goodFactorsAt (factors 9)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe9 : Region (goodFactorsAt (factors 9)) 0 2048 :=
  (region_join (region_join (region_join safe9b0 safe9b256) (region_join safe9b512 safe9b768)) (region_join (region_join safe9b1024 safe9b1280) (region_join safe9b1536 safe9b1792)))

theorem small13 : (factors 13).length ≤ 32 := by decide +kernel

theorem safe13b0 : Region (goodFactorsAt (factors 13)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe13b256 : Region (goodFactorsAt (factors 13)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe13b512 : Region (goodFactorsAt (factors 13)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe13b768 : Region (goodFactorsAt (factors 13)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe13b1024 : Region (goodFactorsAt (factors 13)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe13b1280 : Region (goodFactorsAt (factors 13)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe13b1536 : Region (goodFactorsAt (factors 13)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe13b1792 : Region (goodFactorsAt (factors 13)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe13 : Region (goodFactorsAt (factors 13)) 0 2048 :=
  (region_join (region_join (region_join safe13b0 safe13b256) (region_join safe13b512 safe13b768)) (region_join (region_join safe13b1024 safe13b1280) (region_join safe13b1536 safe13b1792)))


end Erdos23.N5.Tower.Data
