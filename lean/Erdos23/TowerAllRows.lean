import Erdos23.TowerRows00
import Erdos23.TowerRows01
import Erdos23.TowerRows02
import Erdos23.TowerRows03
import Erdos23.TowerRows04
import Erdos23.TowerRows05
import Erdos23.TowerRows06
import Erdos23.TowerRows07
import Erdos23.TowerRows08
import Erdos23.TowerRows09
import Erdos23.TowerRows10
import Erdos23.TowerRows11
import Erdos23.TowerRows12
import Erdos23.TowerRows13
import Erdos23.TowerRows14
import Erdos23.TowerRows15
import Erdos23.TowerRows16
import Erdos23.TowerRows17
import Erdos23.TowerRows18
import Erdos23.TowerRows19
import Erdos23.TowerRows20
import Erdos23.TowerRows21
import Erdos23.TowerRows22
import Erdos23.TowerRows23

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

def incoming7 (i : Nat) : List Join := (if i < 53 then (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then j0 else (if i < 2 then j1 else j2)) else (if i < 4 then j3 else (if i < 5 then j4 else j5))) else (if i < 9 then (if i < 7 then j6 else (if i < 8 then j7 else j8)) else (if i < 11 then (if i < 10 then j9 else j10) else (if i < 12 then j11 else j12)))) else (if i < 19 then (if i < 16 then (if i < 14 then j13 else (if i < 15 then j14 else j15)) else (if i < 17 then j16 else (if i < 18 then j17 else j18))) else (if i < 22 then (if i < 20 then j19 else (if i < 21 then j20 else j21)) else (if i < 24 then (if i < 23 then j22 else j23) else (if i < 25 then j24 else j25))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then j26 else (if i < 28 then j27 else j28)) else (if i < 30 then j29 else (if i < 31 then j30 else j31))) else (if i < 35 then (if i < 33 then j32 else (if i < 34 then j33 else j34)) else (if i < 37 then (if i < 36 then j35 else j36) else (if i < 38 then j37 else j38)))) else (if i < 46 then (if i < 42 then (if i < 40 then j39 else (if i < 41 then j40 else j41)) else (if i < 44 then (if i < 43 then j42 else j43) else (if i < 45 then j44 else j45))) else (if i < 49 then (if i < 47 then j46 else (if i < 48 then j47 else j48)) else (if i < 51 then (if i < 50 then j49 else j50) else (if i < 52 then j51 else j52)))))) else (if i < 80 then (if i < 66 then (if i < 59 then (if i < 56 then (if i < 54 then j53 else (if i < 55 then j54 else j55)) else (if i < 57 then j56 else (if i < 58 then j57 else j58))) else (if i < 62 then (if i < 60 then j59 else (if i < 61 then j60 else j61)) else (if i < 64 then (if i < 63 then j62 else j63) else (if i < 65 then j64 else j65)))) else (if i < 73 then (if i < 69 then (if i < 67 then j66 else (if i < 68 then j67 else j68)) else (if i < 71 then (if i < 70 then j69 else j70) else (if i < 72 then j71 else j72))) else (if i < 76 then (if i < 74 then j73 else (if i < 75 then j74 else j75)) else (if i < 78 then (if i < 77 then j76 else j77) else (if i < 79 then j78 else j79))))) else (if i < 93 then (if i < 86 then (if i < 83 then (if i < 81 then j80 else (if i < 82 then j81 else j82)) else (if i < 84 then j83 else (if i < 85 then j84 else j85))) else (if i < 89 then (if i < 87 then j86 else (if i < 88 then j87 else j88)) else (if i < 91 then (if i < 90 then j89 else j90) else (if i < 92 then j91 else j92)))) else (if i < 100 then (if i < 96 then (if i < 94 then j93 else (if i < 95 then j94 else j95)) else (if i < 98 then (if i < 97 then j96 else j97) else (if i < 99 then j98 else j99))) else (if i < 103 then (if i < 101 then j100 else (if i < 102 then j101 else j102)) else (if i < 105 then (if i < 104 then j103 else j104) else (if i < 106 then j105 else j106)))))))
def words (i : Nat) : Nat → Nat := (if i < 53 then (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then w0 else (if i < 2 then w1 else w2)) else (if i < 4 then w3 else (if i < 5 then w4 else w5))) else (if i < 9 then (if i < 7 then w6 else (if i < 8 then w7 else w8)) else (if i < 11 then (if i < 10 then w9 else w10) else (if i < 12 then w11 else w12)))) else (if i < 19 then (if i < 16 then (if i < 14 then w13 else (if i < 15 then w14 else w15)) else (if i < 17 then w16 else (if i < 18 then w17 else w18))) else (if i < 22 then (if i < 20 then w19 else (if i < 21 then w20 else w21)) else (if i < 24 then (if i < 23 then w22 else w23) else (if i < 25 then w24 else w25))))) else (if i < 39 then (if i < 32 then (if i < 29 then (if i < 27 then w26 else (if i < 28 then w27 else w28)) else (if i < 30 then w29 else (if i < 31 then w30 else w31))) else (if i < 35 then (if i < 33 then w32 else (if i < 34 then w33 else w34)) else (if i < 37 then (if i < 36 then w35 else w36) else (if i < 38 then w37 else w38)))) else (if i < 46 then (if i < 42 then (if i < 40 then w39 else (if i < 41 then w40 else w41)) else (if i < 44 then (if i < 43 then w42 else w43) else (if i < 45 then w44 else w45))) else (if i < 49 then (if i < 47 then w46 else (if i < 48 then w47 else w48)) else (if i < 51 then (if i < 50 then w49 else w50) else (if i < 52 then w51 else w52)))))) else (if i < 80 then (if i < 66 then (if i < 59 then (if i < 56 then (if i < 54 then w53 else (if i < 55 then w54 else w55)) else (if i < 57 then w56 else (if i < 58 then w57 else w58))) else (if i < 62 then (if i < 60 then w59 else (if i < 61 then w60 else w61)) else (if i < 64 then (if i < 63 then w62 else w63) else (if i < 65 then w64 else w65)))) else (if i < 73 then (if i < 69 then (if i < 67 then w66 else (if i < 68 then w67 else w68)) else (if i < 71 then (if i < 70 then w69 else w70) else (if i < 72 then w71 else w72))) else (if i < 76 then (if i < 74 then w73 else (if i < 75 then w74 else w75)) else (if i < 78 then (if i < 77 then w76 else w77) else (if i < 79 then w78 else w79))))) else (if i < 93 then (if i < 86 then (if i < 83 then (if i < 81 then w80 else (if i < 82 then w81 else w82)) else (if i < 84 then w83 else (if i < 85 then w84 else w85))) else (if i < 89 then (if i < 87 then w86 else (if i < 88 then w87 else w88)) else (if i < 91 then (if i < 90 then w89 else w90) else (if i < 92 then w91 else w92)))) else (if i < 100 then (if i < 96 then (if i < 94 then w93 else (if i < 95 then w94 else w95)) else (if i < 98 then (if i < 97 then w96 else w97) else (if i < 99 then w98 else w99))) else (if i < 103 then (if i < 101 then w100 else (if i < 102 then w101 else w102)) else (if i < 105 then (if i < 104 then w103 else w104) else (if i < 106 then w105 else w106)))))))

end Erdos23.N5.Tower.Data
