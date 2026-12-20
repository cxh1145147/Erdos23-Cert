import Erdos23.TowerFactors

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem small0 : (factors 0).length ≤ 32 := by decide +kernel

theorem safe0b0 : Region (goodFactorsAt (factors 0)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe0b256 : Region (goodFactorsAt (factors 0)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe0b512 : Region (goodFactorsAt (factors 0)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe0b768 : Region (goodFactorsAt (factors 0)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe0b1024 : Region (goodFactorsAt (factors 0)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe0b1280 : Region (goodFactorsAt (factors 0)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe0b1536 : Region (goodFactorsAt (factors 0)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe0b1792 : Region (goodFactorsAt (factors 0)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe0 : Region (goodFactorsAt (factors 0)) 0 2048 :=
  (region_join (region_join (region_join safe0b0 safe0b256) (region_join safe0b512 safe0b768)) (region_join (region_join safe0b1024 safe0b1280) (region_join safe0b1536 safe0b1792)))

theorem small4 : (factors 4).length ≤ 32 := by decide +kernel

theorem safe4b0 : Region (goodFactorsAt (factors 4)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe4b256 : Region (goodFactorsAt (factors 4)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe4b512 : Region (goodFactorsAt (factors 4)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe4b768 : Region (goodFactorsAt (factors 4)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe4b1024 : Region (goodFactorsAt (factors 4)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe4b1280 : Region (goodFactorsAt (factors 4)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe4b1536 : Region (goodFactorsAt (factors 4)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe4b1792 : Region (goodFactorsAt (factors 4)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe4 : Region (goodFactorsAt (factors 4)) 0 2048 :=
  (region_join (region_join (region_join safe4b0 safe4b256) (region_join safe4b512 safe4b768)) (region_join (region_join safe4b1024 safe4b1280) (region_join safe4b1536 safe4b1792)))

theorem small8 : (factors 8).length ≤ 32 := by decide +kernel

theorem safe8b0 : Region (goodFactorsAt (factors 8)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe8b256 : Region (goodFactorsAt (factors 8)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe8b512 : Region (goodFactorsAt (factors 8)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe8b768 : Region (goodFactorsAt (factors 8)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe8b1024 : Region (goodFactorsAt (factors 8)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe8b1280 : Region (goodFactorsAt (factors 8)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe8b1536 : Region (goodFactorsAt (factors 8)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe8b1792 : Region (goodFactorsAt (factors 8)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe8 : Region (goodFactorsAt (factors 8)) 0 2048 :=
  (region_join (region_join (region_join safe8b0 safe8b256) (region_join safe8b512 safe8b768)) (region_join (region_join safe8b1024 safe8b1280) (region_join safe8b1536 safe8b1792)))

theorem small12 : (factors 12).length ≤ 32 := by decide +kernel

theorem safe12b0 : Region (goodFactorsAt (factors 12)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe12b256 : Region (goodFactorsAt (factors 12)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe12b512 : Region (goodFactorsAt (factors 12)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe12b768 : Region (goodFactorsAt (factors 12)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe12b1024 : Region (goodFactorsAt (factors 12)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe12b1280 : Region (goodFactorsAt (factors 12)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe12b1536 : Region (goodFactorsAt (factors 12)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe12b1792 : Region (goodFactorsAt (factors 12)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe12 : Region (goodFactorsAt (factors 12)) 0 2048 :=
  (region_join (region_join (region_join safe12b0 safe12b256) (region_join safe12b512 safe12b768)) (region_join (region_join safe12b1024 safe12b1280) (region_join safe12b1536 safe12b1792)))


end Erdos23.N5.Tower.Data
