import Erdos23.TowerEnd9
import Erdos23.TowerStart7
import Erdos23.TowerSum8a0
import Erdos23.TowerSum8a3
import Erdos23.TowerSum8a4
import Erdos23.TowerSum8a5
import Erdos23.TowerSum8a9
import Erdos23.TowerSum8a11
import Erdos23.TowerSum8a13
import Erdos23.TowerSum8a17
import Erdos23.TowerSum8a22
import Erdos23.TowerSum8a25
import Erdos23.TowerSum8a30
import Erdos23.TowerSum8a37
import Erdos23.TowerSum8a42
import Erdos23.TowerSum8a49
import Erdos23.TowerSum8a56
import Erdos23.TowerSum8a59
import Erdos23.TowerSum8a65
import Erdos23.TowerSum8a70
import Erdos23.TowerSum8a78
import Erdos23.TowerSum8a82
import Erdos23.TowerSum8a89
import Erdos23.TowerSum8a97
import Erdos23.TowerSum8a105
import Erdos23.TowerSum8a115
import Erdos23.TowerSum8a126
import Erdos23.TowerSum8a135
import Erdos23.TowerSum8a143
import Erdos23.TowerSum8a150
import Erdos23.TowerSum8a158
import Erdos23.TowerSum8a168
import Erdos23.TowerSum8a176
import Erdos23.TowerSum8a186
import Erdos23.TowerSum8a201
import Erdos23.TowerSum8a214
import Erdos23.TowerSum8a228
import Erdos23.TowerSum8a239
import Erdos23.TowerSum8a247
import Erdos23.TowerSum8a257
import Erdos23.TowerSum8a270
import Erdos23.TowerSum8a280
import Erdos23.TowerSum8a290
import Erdos23.TowerSum8a302
import Erdos23.TowerSum8a315
import Erdos23.TowerSum8a326
import Erdos23.TowerSum8a340
import Erdos23.TowerSum8a352
import Erdos23.TowerSum8a371
import Erdos23.TowerSum8a391

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem all8 : Region (allAt 256 finalTest) 0 410 :=
  (region_join (region_join (region_join (region_join (region_join check8a0 (region_join check8a3 check8a4)) (region_join check8a5 (region_join check8a9 check8a11))) (region_join (region_join check8a13 (region_join check8a17 check8a22)) (region_join check8a25 (region_join check8a30 check8a37)))) (region_join (region_join (region_join check8a42 (region_join check8a49 check8a56)) (region_join check8a59 (region_join check8a65 check8a70))) (region_join (region_join check8a78 (region_join check8a82 check8a89)) (region_join check8a97 (region_join check8a105 check8a115))))) (region_join (region_join (region_join (region_join check8a126 (region_join check8a135 check8a143)) (region_join check8a150 (region_join check8a158 check8a168))) (region_join (region_join check8a176 (region_join check8a186 check8a201)) (region_join check8a214 (region_join check8a228 check8a239)))) (region_join (region_join (region_join check8a247 (region_join check8a257 check8a270)) (region_join check8a280 (region_join check8a290 check8a302))) (region_join (region_join check8a315 (region_join check8a326 check8a340)) (region_join check8a352 (region_join check8a371 check8a391))))))

end Erdos23.N5.Tower.Data
