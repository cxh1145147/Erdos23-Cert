import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a802b802 : Region (r9.backward) 802 806 := by
  apply region_ok
  decide +kernel

theorem back9a802b806 : Region (r9.backward) 806 811 := by
  apply region_ok
  decide +kernel

theorem back9a802b811 : Region (r9.backward) 811 817 := by
  apply region_ok
  decide +kernel

theorem back9a802b817 : Region (r9.backward) 817 822 := by
  apply region_ok
  decide +kernel

theorem back9a802b822 : Region (r9.backward) 822 829 := by
  apply region_ok
  decide +kernel

theorem back9a802b829 : Region (r9.backward) 829 834 := by
  apply region_ok
  decide +kernel

theorem back9a802b834 : Region (r9.backward) 834 841 := by
  apply region_ok
  decide +kernel

theorem back9a802b841 : Region (r9.backward) 841 848 := by
  apply region_ok
  decide +kernel

theorem back9a802b848 : Region (r9.backward) 848 856 := by
  apply region_ok
  decide +kernel

theorem back9a802b856 : Region (r9.backward) 856 864 := by
  apply region_ok
  decide +kernel

theorem back9a802b864 : Region (r9.backward) 864 869 := by
  apply region_ok
  decide +kernel

theorem back9a802 : Region (r9.backward) 802 869 :=
  (region_join (region_join (region_join back9a802b802 back9a802b806) (region_join back9a802b811 (region_join back9a802b817 back9a802b822))) (region_join (region_join back9a802b829 (region_join back9a802b834 back9a802b841)) (region_join back9a802b848 (region_join back9a802b856 back9a802b864))))


end Erdos23.N5.Tower.Data
