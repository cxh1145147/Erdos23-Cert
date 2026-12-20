import Erdos23.TowerIndex9

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem back9a1833b1833 : Region (r9.backward) 1833 1840 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1840 : Region (r9.backward) 1840 1848 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1848 : Region (r9.backward) 1848 1855 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1855 : Region (r9.backward) 1855 1865 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1865 : Region (r9.backward) 1865 1876 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1876 : Region (r9.backward) 1876 1886 := by
  apply region_ok
  decide +kernel

theorem back9a1833b1886 : Region (r9.backward) 1886 1897 := by
  apply region_ok
  decide +kernel

theorem back9a1833 : Region (r9.backward) 1833 1897 :=
  (region_join (region_join back9a1833b1833 (region_join back9a1833b1840 back9a1833b1848)) (region_join (region_join back9a1833b1855 back9a1833b1865) (region_join back9a1833b1876 back9a1833b1886)))


end Erdos23.N5.Tower.Data
