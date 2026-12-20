import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a370b370 : Region (r9.backward) 370 380 := by
  apply region_ok
  decide +kernel

theorem back9a370b380 : Region (r9.backward) 380 391 := by
  apply region_ok
  decide +kernel

theorem back9a370b391 : Region (r9.backward) 391 398 := by
  apply region_ok
  decide +kernel

theorem back9a370b398 : Region (r9.backward) 398 404 := by
  apply region_ok
  decide +kernel

theorem back9a370b404 : Region (r9.backward) 404 409 := by
  apply region_ok
  decide +kernel

theorem back9a370b409 : Region (r9.backward) 409 416 := by
  apply region_ok
  decide +kernel

theorem back9a370b416 : Region (r9.backward) 416 424 := by
  apply region_ok
  decide +kernel

theorem back9a370b424 : Region (r9.backward) 424 431 := by
  apply region_ok
  decide +kernel

theorem back9a370b431 : Region (r9.backward) 431 436 := by
  apply region_ok
  decide +kernel

theorem back9a370b436 : Region (r9.backward) 436 442 := by
  apply region_ok
  decide +kernel

theorem back9a370b442 : Region (r9.backward) 442 445 := by
  apply region_ok
  decide +kernel

theorem back9a370 : Region (r9.backward) 370 445 :=
  (region_join (region_join (region_join back9a370b370 back9a370b380) (region_join back9a370b391 (region_join back9a370b398 back9a370b404))) (region_join (region_join back9a370b409 (region_join back9a370b416 back9a370b424)) (region_join back9a370b431 (region_join back9a370b436 back9a370b442))))


end Erdos23.N5.Tower.Data
