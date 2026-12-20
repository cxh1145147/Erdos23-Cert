import Erdos23.TowerRoute
import Erdos23.TowerIndex1

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

def graph2 (i : Nat) : Nat := (if i < 1 then 0x0 else 0x202)
def incoming2 (i : Nat) : List Link := (if i < 1 then [⟨0,0,0x1⟩] else [⟨0,1,0x1⟩])
def locate2 (i z : Nat) : Nat := ((0x10000000) >>> (20*z)) % 1048576
def r2 := links 1 1 2 graph1 graph2 incoming2 locate2

end Erdos23.N5.Tower.Data
