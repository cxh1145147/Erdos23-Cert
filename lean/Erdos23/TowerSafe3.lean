import Erdos23.TowerFactors

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem small3 : (factors 3).length ≤ 32 := by decide +kernel

theorem safe3b0 : Region (goodFactorsAt (factors 3)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe3b256 : Region (goodFactorsAt (factors 3)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe3b512 : Region (goodFactorsAt (factors 3)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe3b768 : Region (goodFactorsAt (factors 3)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe3b1024 : Region (goodFactorsAt (factors 3)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe3b1280 : Region (goodFactorsAt (factors 3)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe3b1536 : Region (goodFactorsAt (factors 3)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe3b1792 : Region (goodFactorsAt (factors 3)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe3 : Region (goodFactorsAt (factors 3)) 0 2048 :=
  (region_join (region_join (region_join safe3b0 safe3b256) (region_join safe3b512 safe3b768)) (region_join (region_join safe3b1024 safe3b1280) (region_join safe3b1536 safe3b1792)))

theorem small7 : (factors 7).length ≤ 32 := by decide +kernel

theorem safe7b0 : Region (goodFactorsAt (factors 7)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe7b256 : Region (goodFactorsAt (factors 7)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe7b512 : Region (goodFactorsAt (factors 7)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe7b768 : Region (goodFactorsAt (factors 7)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe7b1024 : Region (goodFactorsAt (factors 7)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe7b1280 : Region (goodFactorsAt (factors 7)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe7b1536 : Region (goodFactorsAt (factors 7)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe7b1792 : Region (goodFactorsAt (factors 7)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe7 : Region (goodFactorsAt (factors 7)) 0 2048 :=
  (region_join (region_join (region_join safe7b0 safe7b256) (region_join safe7b512 safe7b768)) (region_join (region_join safe7b1024 safe7b1280) (region_join safe7b1536 safe7b1792)))

theorem small11 : (factors 11).length ≤ 32 := by decide +kernel

theorem safe11b0 : Region (goodFactorsAt (factors 11)) 0 256 := by
  apply region_ok
  decide +kernel

theorem safe11b256 : Region (goodFactorsAt (factors 11)) 256 512 := by
  apply region_ok
  decide +kernel

theorem safe11b512 : Region (goodFactorsAt (factors 11)) 512 768 := by
  apply region_ok
  decide +kernel

theorem safe11b768 : Region (goodFactorsAt (factors 11)) 768 1024 := by
  apply region_ok
  decide +kernel

theorem safe11b1024 : Region (goodFactorsAt (factors 11)) 1024 1280 := by
  apply region_ok
  decide +kernel

theorem safe11b1280 : Region (goodFactorsAt (factors 11)) 1280 1536 := by
  apply region_ok
  decide +kernel

theorem safe11b1536 : Region (goodFactorsAt (factors 11)) 1536 1792 := by
  apply region_ok
  decide +kernel

theorem safe11b1792 : Region (goodFactorsAt (factors 11)) 1792 2048 := by
  apply region_ok
  decide +kernel

theorem safe11 : Region (goodFactorsAt (factors 11)) 0 2048 :=
  (region_join (region_join (region_join safe11b0 safe11b256) (region_join safe11b512 safe11b768)) (region_join (region_join safe11b1024 safe11b1280) (region_join safe11b1536 safe11b1792)))


end Erdos23.N5.Tower.Data
