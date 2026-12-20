import Erdos23.TowerBlock
import Erdos23.TowerAllRows
import Erdos23.TowerSafe0
import Erdos23.TowerSafe1
import Erdos23.TowerSafe2
import Erdos23.TowerSafe3
import Erdos23.TowerBundles00
import Erdos23.TowerBundles01
import Erdos23.TowerBundles02
import Erdos23.TowerBundles03
import Erdos23.TowerBundles04
import Erdos23.TowerBundles05
import Erdos23.TowerBundles06
import Erdos23.TowerBundles07
import Erdos23.TowerBundles08
import Erdos23.TowerBundles09
import Erdos23.TowerBundles10
import Erdos23.TowerBundles11
import Erdos23.TowerBundles12
import Erdos23.TowerBundles13
import Erdos23.TowerBundles14
import Erdos23.TowerBundles15
import Erdos23.TowerBundles16
import Erdos23.TowerBundles17
import Erdos23.TowerBundles18
import Erdos23.TowerBundles19
import Erdos23.TowerBundles20
import Erdos23.TowerBundles21
import Erdos23.TowerBundles22
import Erdos23.TowerBundles23

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000


def Span (p : ℕ → Prop) (a b : ℕ) := ∀ i, a ≤ i → i < b → p i

theorem span_one (p : ℕ → Prop) (a : ℕ) (h : p a) : Span p a (a+1) := by
  intro i lo hi
  rwa [show i = a by omega]

theorem span_join {p : ℕ → Prop} {a b c : ℕ} (l : Span p a b) (r : Span p b c) :
    Span p a c := by
  intro i lo hi
  by_cases h : i < b
  · exact l i lo h
  · exact r i (by omega) hi

def validFactors (i : ℕ) := Safe (factors i)
def validWords (i : ℕ) := Region (RowTest factors (graph7 i) (incoming7 i) (words i)) 0 128

theorem fac0 : validFactors 0 := safe_of_tests small0 safe0
theorem fac1 : validFactors 1 := safe_of_tests small1 safe1
theorem fac2 : validFactors 2 := safe_of_tests small2 safe2
theorem fac3 : validFactors 3 := safe_of_tests small3 safe3
theorem fac4 : validFactors 4 := safe_of_tests small4 safe4
theorem fac5 : validFactors 5 := safe_of_tests small5 safe5
theorem fac6 : validFactors 6 := safe_of_tests small6 safe6
theorem fac7 : validFactors 7 := safe_of_tests small7 safe7
theorem fac8 : validFactors 8 := safe_of_tests small8 safe8
theorem fac9 : validFactors 9 := safe_of_tests small9 safe9
theorem fac10 : validFactors 10 := safe_of_tests small10 safe10
theorem fac11 : validFactors 11 := safe_of_tests small11 safe11
theorem fac12 : validFactors 12 := safe_of_tests small12 safe12
theorem fac13 : validFactors 13 := safe_of_tests small13 safe13

theorem allFactors : Span validFactors 0 14 :=
  (span_join (span_join (span_join (span_one validFactors 0 fac0) (span_join (span_one validFactors 1 fac1) (span_one validFactors 2 fac2))) (span_join (span_join (span_one validFactors 3 fac3) (span_one validFactors 4 fac4)) (span_join (span_one validFactors 5 fac5) (span_one validFactors 6 fac6)))) (span_join (span_join (span_one validFactors 7 fac7) (span_join (span_one validFactors 8 fac8) (span_one validFactors 9 fac9))) (span_join (span_join (span_one validFactors 10 fac10) (span_one validFactors 11 fac11)) (span_join (span_one validFactors 12 fac12) (span_one validFactors 13 fac13)))))

theorem row0 : validWords 0 := valid0
theorem row1 : validWords 1 := valid1
theorem row2 : validWords 2 := valid2
theorem row3 : validWords 3 := valid3
theorem row4 : validWords 4 := valid4
theorem row5 : validWords 5 := valid5
theorem row6 : validWords 6 := valid6
theorem row7 : validWords 7 := valid7
theorem row8 : validWords 8 := valid8
theorem row9 : validWords 9 := valid9
theorem row10 : validWords 10 := valid10
theorem row11 : validWords 11 := valid11
theorem row12 : validWords 12 := valid12
theorem row13 : validWords 13 := valid13
theorem row14 : validWords 14 := valid14
theorem row15 : validWords 15 := valid15
theorem row16 : validWords 16 := valid16
theorem row17 : validWords 17 := valid17
theorem row18 : validWords 18 := valid18
theorem row19 : validWords 19 := valid19
theorem row20 : validWords 20 := valid20
theorem row21 : validWords 21 := valid21
theorem row22 : validWords 22 := valid22
theorem row23 : validWords 23 := valid23
theorem row24 : validWords 24 := valid24
theorem row25 : validWords 25 := valid25
theorem row26 : validWords 26 := valid26
theorem row27 : validWords 27 := valid27
theorem row28 : validWords 28 := valid28
theorem row29 : validWords 29 := valid29
theorem row30 : validWords 30 := valid30
theorem row31 : validWords 31 := valid31
theorem row32 : validWords 32 := valid32
theorem row33 : validWords 33 := valid33
theorem row34 : validWords 34 := valid34
theorem row35 : validWords 35 := valid35
theorem row36 : validWords 36 := valid36
theorem row37 : validWords 37 := valid37
theorem row38 : validWords 38 := valid38
theorem row39 : validWords 39 := valid39
theorem row40 : validWords 40 := valid40
theorem row41 : validWords 41 := valid41
theorem row42 : validWords 42 := valid42
theorem row43 : validWords 43 := valid43
theorem row44 : validWords 44 := valid44
theorem row45 : validWords 45 := valid45
theorem row46 : validWords 46 := valid46
theorem row47 : validWords 47 := valid47
theorem row48 : validWords 48 := valid48
theorem row49 : validWords 49 := valid49
theorem row50 : validWords 50 := valid50
theorem row51 : validWords 51 := valid51
theorem row52 : validWords 52 := valid52
theorem row53 : validWords 53 := valid53
theorem row54 : validWords 54 := valid54
theorem row55 : validWords 55 := valid55
theorem row56 : validWords 56 := valid56
theorem row57 : validWords 57 := valid57
theorem row58 : validWords 58 := valid58
theorem row59 : validWords 59 := valid59
theorem row60 : validWords 60 := valid60
theorem row61 : validWords 61 := valid61
theorem row62 : validWords 62 := valid62
theorem row63 : validWords 63 := valid63
theorem row64 : validWords 64 := valid64
theorem row65 : validWords 65 := valid65
theorem row66 : validWords 66 := valid66
theorem row67 : validWords 67 := valid67
theorem row68 : validWords 68 := valid68
theorem row69 : validWords 69 := valid69
theorem row70 : validWords 70 := valid70
theorem row71 : validWords 71 := valid71
theorem row72 : validWords 72 := valid72
theorem row73 : validWords 73 := valid73
theorem row74 : validWords 74 := valid74
theorem row75 : validWords 75 := valid75
theorem row76 : validWords 76 := valid76
theorem row77 : validWords 77 := valid77
theorem row78 : validWords 78 := valid78
theorem row79 : validWords 79 := valid79
theorem row80 : validWords 80 := valid80
theorem row81 : validWords 81 := valid81
theorem row82 : validWords 82 := valid82
theorem row83 : validWords 83 := valid83
theorem row84 : validWords 84 := valid84
theorem row85 : validWords 85 := valid85
theorem row86 : validWords 86 := valid86
theorem row87 : validWords 87 := valid87
theorem row88 : validWords 88 := valid88
theorem row89 : validWords 89 := valid89
theorem row90 : validWords 90 := valid90
theorem row91 : validWords 91 := valid91
theorem row92 : validWords 92 := valid92
theorem row93 : validWords 93 := valid93
theorem row94 : validWords 94 := valid94
theorem row95 : validWords 95 := valid95
theorem row96 : validWords 96 := valid96
theorem row97 : validWords 97 := valid97
theorem row98 : validWords 98 := valid98
theorem row99 : validWords 99 := valid99
theorem row100 : validWords 100 := valid100
theorem row101 : validWords 101 := valid101
theorem row102 : validWords 102 := valid102
theorem row103 : validWords 103 := valid103
theorem row104 : validWords 104 := valid104
theorem row105 : validWords 105 := valid105
theorem row106 : validWords 106 := valid106

theorem allWords : Span validWords 0 107 :=
  (span_join (span_join (span_join (span_join (span_join (span_join (span_one validWords 0 row0) (span_join (span_one validWords 1 row1) (span_one validWords 2 row2))) (span_join (span_one validWords 3 row3) (span_join (span_one validWords 4 row4) (span_one validWords 5 row5)))) (span_join (span_join (span_one validWords 6 row6) (span_join (span_one validWords 7 row7) (span_one validWords 8 row8))) (span_join (span_join (span_one validWords 9 row9) (span_one validWords 10 row10)) (span_join (span_one validWords 11 row11) (span_one validWords 12 row12))))) (span_join (span_join (span_join (span_one validWords 13 row13) (span_join (span_one validWords 14 row14) (span_one validWords 15 row15))) (span_join (span_one validWords 16 row16) (span_join (span_one validWords 17 row17) (span_one validWords 18 row18)))) (span_join (span_join (span_one validWords 19 row19) (span_join (span_one validWords 20 row20) (span_one validWords 21 row21))) (span_join (span_join (span_one validWords 22 row22) (span_one validWords 23 row23)) (span_join (span_one validWords 24 row24) (span_one validWords 25 row25)))))) (span_join (span_join (span_join (span_join (span_one validWords 26 row26) (span_join (span_one validWords 27 row27) (span_one validWords 28 row28))) (span_join (span_one validWords 29 row29) (span_join (span_one validWords 30 row30) (span_one validWords 31 row31)))) (span_join (span_join (span_one validWords 32 row32) (span_join (span_one validWords 33 row33) (span_one validWords 34 row34))) (span_join (span_join (span_one validWords 35 row35) (span_one validWords 36 row36)) (span_join (span_one validWords 37 row37) (span_one validWords 38 row38))))) (span_join (span_join (span_join (span_one validWords 39 row39) (span_join (span_one validWords 40 row40) (span_one validWords 41 row41))) (span_join (span_join (span_one validWords 42 row42) (span_one validWords 43 row43)) (span_join (span_one validWords 44 row44) (span_one validWords 45 row45)))) (span_join (span_join (span_one validWords 46 row46) (span_join (span_one validWords 47 row47) (span_one validWords 48 row48))) (span_join (span_join (span_one validWords 49 row49) (span_one validWords 50 row50)) (span_join (span_one validWords 51 row51) (span_one validWords 52 row52))))))) (span_join (span_join (span_join (span_join (span_join (span_one validWords 53 row53) (span_join (span_one validWords 54 row54) (span_one validWords 55 row55))) (span_join (span_one validWords 56 row56) (span_join (span_one validWords 57 row57) (span_one validWords 58 row58)))) (span_join (span_join (span_one validWords 59 row59) (span_join (span_one validWords 60 row60) (span_one validWords 61 row61))) (span_join (span_join (span_one validWords 62 row62) (span_one validWords 63 row63)) (span_join (span_one validWords 64 row64) (span_one validWords 65 row65))))) (span_join (span_join (span_join (span_one validWords 66 row66) (span_join (span_one validWords 67 row67) (span_one validWords 68 row68))) (span_join (span_join (span_one validWords 69 row69) (span_one validWords 70 row70)) (span_join (span_one validWords 71 row71) (span_one validWords 72 row72)))) (span_join (span_join (span_one validWords 73 row73) (span_join (span_one validWords 74 row74) (span_one validWords 75 row75))) (span_join (span_join (span_one validWords 76 row76) (span_one validWords 77 row77)) (span_join (span_one validWords 78 row78) (span_one validWords 79 row79)))))) (span_join (span_join (span_join (span_join (span_one validWords 80 row80) (span_join (span_one validWords 81 row81) (span_one validWords 82 row82))) (span_join (span_one validWords 83 row83) (span_join (span_one validWords 84 row84) (span_one validWords 85 row85)))) (span_join (span_join (span_one validWords 86 row86) (span_join (span_one validWords 87 row87) (span_one validWords 88 row88))) (span_join (span_join (span_one validWords 89 row89) (span_one validWords 90 row90)) (span_join (span_one validWords 91 row91) (span_one validWords 92 row92))))) (span_join (span_join (span_join (span_one validWords 93 row93) (span_join (span_one validWords 94 row94) (span_one validWords 95 row95))) (span_join (span_join (span_one validWords 96 row96) (span_one validWords 97 row97)) (span_join (span_one validWords 98 row98) (span_one validWords 99 row99)))) (span_join (span_join (span_one validWords 100 row100) (span_join (span_one validWords 101 row101) (span_one validWords 102 row102))) (span_join (span_join (span_one validWords 103 row103) (span_one validWords 104 row104)) (span_join (span_one validWords 105 row105) (span_one validWords 106 row106))))))))

end Erdos23.N5.Tower.Data
