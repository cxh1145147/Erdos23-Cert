import Erdos23.TowerFactors

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem small2 : (factors 2).length ≤ 32 := by decide +kernel

theorem safe2b0 : Region (goodFactorsAt (factors 2)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe2b256 : Region (goodFactorsAt (factors 2)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe2b512 : Region (goodFactorsAt (factors 2)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe2b768 : Region (goodFactorsAt (factors 2)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe2b1024 : Region (goodFactorsAt (factors 2)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe2b1280 : Region (goodFactorsAt (factors 2)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe2b1536 : Region (goodFactorsAt (factors 2)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe2b1792 : Region (goodFactorsAt (factors 2)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe2 : Region (goodFactorsAt (factors 2)) 0 2048 :=
  (region_join (region_join (region_join safe2b0 safe2b256) (region_join safe2b512 safe2b768)) (region_join (region_join safe2b1024 safe2b1280) (region_join safe2b1536 safe2b1792)))

theorem small6 : (factors 6).length ≤ 32 := by decide +kernel

theorem safe6b0 : Region (goodFactorsAt (factors 6)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe6b256 : Region (goodFactorsAt (factors 6)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe6b512 : Region (goodFactorsAt (factors 6)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe6b768 : Region (goodFactorsAt (factors 6)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe6b1024 : Region (goodFactorsAt (factors 6)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe6b1280 : Region (goodFactorsAt (factors 6)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe6b1536 : Region (goodFactorsAt (factors 6)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe6b1792 : Region (goodFactorsAt (factors 6)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe6 : Region (goodFactorsAt (factors 6)) 0 2048 :=
  (region_join (region_join (region_join safe6b0 safe6b256) (region_join safe6b512 safe6b768)) (region_join (region_join safe6b1024 safe6b1280) (region_join safe6b1536 safe6b1792)))

theorem small10 : (factors 10).length ≤ 32 := by decide +kernel

theorem safe10b0 : Region (goodFactorsAt (factors 10)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe10b256 : Region (goodFactorsAt (factors 10)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe10b512 : Region (goodFactorsAt (factors 10)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe10b768 : Region (goodFactorsAt (factors 10)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe10b1024 : Region (goodFactorsAt (factors 10)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe10b1280 : Region (goodFactorsAt (factors 10)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe10b1536 : Region (goodFactorsAt (factors 10)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe10b1792 : Region (goodFactorsAt (factors 10)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe10 : Region (goodFactorsAt (factors 10)) 0 2048 :=
  (region_join (region_join (region_join safe10b0 safe10b256) (region_join safe10b512 safe10b768)) (region_join (region_join safe10b1024 safe10b1280) (region_join safe10b1536 safe10b1792)))


end Erdos23.N5.Tower.Data
