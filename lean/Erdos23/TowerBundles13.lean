import Erdos23.TowerRows13

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem valid15b0 : Region (RowTest factors (graph7 15) j15 w15) 0 72 := by
  apply region_ok
  decide +kernel

theorem valid15b72 : Region (RowTest factors (graph7 15) j15 w15) 72 128 := by
  apply region_ok
  decide +kernel

theorem valid15 : Region (RowTest factors (graph7 15) j15 w15) 0 128 :=
  (region_join valid15b0 valid15b72)

theorem valid30b0 : Region (RowTest factors (graph7 30) j30 w30) 0 7 := by
  apply region_ok
  decide +kernel

theorem valid30b7 : Region (RowTest factors (graph7 30) j30 w30) 7 14 := by
  apply region_ok
  decide +kernel

theorem valid30b14 : Region (RowTest factors (graph7 30) j30 w30) 14 21 := by
  apply region_ok
  decide +kernel

theorem valid30b21 : Region (RowTest factors (graph7 30) j30 w30) 21 28 := by
  apply region_ok
  decide +kernel

theorem valid30b28 : Region (RowTest factors (graph7 30) j30 w30) 28 56 := by
  apply region_ok
  decide +kernel

theorem valid30b56 : Region (RowTest factors (graph7 30) j30 w30) 56 128 := by
  apply region_ok
  decide +kernel

theorem valid30 : Region (RowTest factors (graph7 30) j30 w30) 0 128 :=
  (region_join (region_join valid30b0 (region_join valid30b7 valid30b14)) (region_join valid30b21 (region_join valid30b28 valid30b56)))

theorem valid68b0 : Region (RowTest factors (graph7 68) j68 w68) 0 128 := by
  apply region_ok
  decide +kernel

theorem valid68 : Region (RowTest factors (graph7 68) j68 w68) 0 128 :=
  valid68b0

theorem valid74b0 : Region (RowTest factors (graph7 74) j74 w74) 0 10 := by
  apply region_ok
  decide +kernel

theorem valid74b10 : Region (RowTest factors (graph7 74) j74 w74) 10 32 := by
  apply region_ok
  decide +kernel

theorem valid74b32 : Region (RowTest factors (graph7 74) j74 w74) 32 80 := by
  apply region_ok
  decide +kernel

theorem valid74b80 : Region (RowTest factors (graph7 74) j74 w74) 80 128 := by
  apply region_ok
  decide +kernel

theorem valid74 : Region (RowTest factors (graph7 74) j74 w74) 0 128 :=
  (region_join (region_join valid74b0 valid74b10) (region_join valid74b32 valid74b80))

theorem valid76b0 : Region (RowTest factors (graph7 76) j76 w76) 0 12 := by
  apply region_ok
  decide +kernel

theorem valid76b12 : Region (RowTest factors (graph7 76) j76 w76) 12 48 := by
  apply region_ok
  decide +kernel

theorem valid76b48 : Region (RowTest factors (graph7 76) j76 w76) 48 128 := by
  apply region_ok
  decide +kernel

theorem valid76 : Region (RowTest factors (graph7 76) j76 w76) 0 128 :=
  (region_join valid76b0 (region_join valid76b12 valid76b48))


end Erdos23.N5.Tower.Data
