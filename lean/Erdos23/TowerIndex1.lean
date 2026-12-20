import Erdos23.TowerRoute

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

def graph0 (i : Nat) : Nat := 0x0
def graph1 (i : Nat) : Nat := 0x0
def incoming1 (i : Nat) : List Link := [⟨0,0,0x0⟩]
def locate1 (i z : Nat) : Nat := ((0x0) >>> (20*z)) % 1048576
def r1 := links 0 1 1 graph0 graph1 incoming1 locate1

end Erdos23.N5.Tower.Data
