import Erdos23.TowerRoute
import Erdos23.TowerIndex2

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

def graph3 (i : Nat) : Nat := (if i < 1 then 0x0 else (if i < 2 then 0x40004 else 0xc0804))
def incoming3 (i : Nat) : List Link := (if i < 1 then [⟨0,0,0x102⟩] else (if i < 2 then [⟨0,1,0x102⟩,⟨0,2,0x12⟩,⟨1,0,0x201⟩] else [⟨0,3,0x102⟩,⟨1,1,0x21⟩,⟨1,2,0x201⟩]))
def locate3 (i z : Nat) : Nat := (((if i < 1 then 0x200001010010000000 else 0x2020020100102)) >>> (20*z)) % 1048576
def r3 := links 2 2 3 graph2 graph3 incoming3 locate3

end Erdos23.N5.Tower.Data
