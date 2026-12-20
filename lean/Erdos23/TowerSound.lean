import Erdos23.TowerFwd1a0
import Erdos23.TowerBack1a0
import Erdos23.TowerFwd2a0
import Erdos23.TowerBack2a0
import Erdos23.TowerFwd3a0
import Erdos23.TowerBack3a0
import Erdos23.TowerFwd4a0
import Erdos23.TowerBack4a0
import Erdos23.TowerFwd5a0
import Erdos23.TowerBack5a0
import Erdos23.TowerFwd7a0
import Erdos23.TowerBack7a0
import Erdos23.TowerBack7a10
import Erdos23.TowerBack7a15
import Erdos23.TowerBack7a19
import Erdos23.TowerBack7a22
import Erdos23.TowerBack7a29
import Erdos23.TowerBack7a38
import Erdos23.TowerBack7a43
import Erdos23.TowerBack7a48
import Erdos23.TowerBack7a54
import Erdos23.TowerBack7a58
import Erdos23.TowerBack7a63
import Erdos23.TowerBack7a74
import Erdos23.TowerBack7a79
import Erdos23.TowerBack7a84
import Erdos23.TowerBack7a95
import Erdos23.TowerBack7a105
import Erdos23.TowerFwd8a0
import Erdos23.TowerBack8a0
import Erdos23.TowerBack8a71
import Erdos23.TowerBack8a155
import Erdos23.TowerBack8a249
import Erdos23.TowerBack8a341
import Erdos23.TowerFwd9a0
import Erdos23.TowerFwd9a80
import Erdos23.TowerFwd9a160
import Erdos23.TowerFwd9a240
import Erdos23.TowerFwd9a320
import Erdos23.TowerFwd9a400
import Erdos23.TowerBack9a0
import Erdos23.TowerBack9a44
import Erdos23.TowerBack9a96
import Erdos23.TowerBack9a158
import Erdos23.TowerBack9a229
import Erdos23.TowerBack9a295
import Erdos23.TowerBack9a370
import Erdos23.TowerBack9a445
import Erdos23.TowerBack9a520
import Erdos23.TowerBack9a591
import Erdos23.TowerBack9a656
import Erdos23.TowerBack9a728
import Erdos23.TowerBack9a802
import Erdos23.TowerBack9a869
import Erdos23.TowerBack9a949
import Erdos23.TowerBack9a1025
import Erdos23.TowerBack9a1121
import Erdos23.TowerBack9a1192
import Erdos23.TowerBack9a1271
import Erdos23.TowerBack9a1343
import Erdos23.TowerBack9a1424
import Erdos23.TowerBack9a1500
import Erdos23.TowerBack9a1586
import Erdos23.TowerBack9a1666
import Erdos23.TowerBack9a1747
import Erdos23.TowerBack9a1833

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

theorem sound1 : r1.Sound := ⟨forward1a0,back1a0⟩

theorem sound2 : r2.Sound := ⟨forward2a0,back2a0⟩

theorem sound3 : r3.Sound := ⟨forward3a0,back3a0⟩

theorem sound4 : r4.Sound := ⟨forward4a0,back4a0⟩

theorem sound5 : r5.Sound := ⟨forward5a0,back5a0⟩

theorem sound7 : r7.Sound := ⟨forward7a0,(region_join (region_join (region_join (region_join back7a0 back7a10) (region_join back7a15 back7a19)) (region_join (region_join back7a22 back7a29) (region_join back7a38 back7a43))) (region_join (region_join (region_join back7a48 back7a54) (region_join back7a58 back7a63)) (region_join (region_join back7a74 back7a79) (region_join back7a84 (region_join back7a95 back7a105)))))⟩

theorem sound8 : r8.Sound := ⟨forward8a0,(region_join (region_join back8a0 back8a71) (region_join back8a155 (region_join back8a249 back8a341)))⟩

theorem sound9 : r9.Sound := ⟨(region_join (region_join forward9a0 (region_join forward9a80 forward9a160)) (region_join forward9a240 (region_join forward9a320 forward9a400))),(region_join (region_join (region_join (region_join back9a0 (region_join back9a44 back9a96)) (region_join back9a158 (region_join back9a229 back9a295))) (region_join (region_join back9a370 (region_join back9a445 back9a520)) (region_join (region_join back9a591 back9a656) (region_join back9a728 back9a802)))) (region_join (region_join (region_join back9a869 (region_join back9a949 back9a1025)) (region_join back9a1121 (region_join back9a1192 back9a1271))) (region_join (region_join back9a1343 (region_join back9a1424 back9a1500)) (region_join (region_join back9a1586 back9a1666) (region_join back9a1747 back9a1833)))))⟩


end Erdos23.N5.Tower.Data
