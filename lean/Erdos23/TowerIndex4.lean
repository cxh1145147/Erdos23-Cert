import Erdos23.TowerRoute
import Erdos23.TowerIndex3

/-! Generated from nine.json. All finite checks use kernel reduction. -/
namespace Erdos23.N5.Tower.Data
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 18000

def graph4 (i : Nat) : Nat := (if i < 3 then (if i < 1 then 0x0 else (if i < 2 then 0x8000008 else 0x18001008)) else (if i < 5 then (if i < 4 then 0x38201008 else 0x10041004) else (if i < 6 then 0x1804100c else 0x180c180c)))
def incoming4 (i : Nat) : List Link := (if i < 3 then (if i < 1 then [⟨0,0,0x2103⟩] else (if i < 2 then [⟨0,1,0x2103⟩,⟨0,2,0x2013⟩,⟨0,4,0x213⟩,⟨1,0,0x3102⟩] else [⟨0,3,0x2103⟩,⟨0,5,0x1203⟩,⟨0,6,0x1023⟩,⟨1,1,0x231⟩,⟨1,4,0x3201⟩,⟨2,0,0x3102⟩])) else (if i < 5 then (if i < 4 then [⟨0,7,0x2103⟩,⟨2,4,0x3102⟩] else [⟨1,2,0x2103⟩]) else (if i < 6 then [⟨1,3,0x2103⟩,⟨1,6,0x123⟩,⟨2,1,0x3102⟩,⟨2,2,0x3012⟩] else [⟨2,3,0x2103⟩])))
def locate4 (i z : Nat) : Nat := (((if i < 1 then 0x30000202002010010200200001010010000000 else (if i < 2 then 0x501000000020400500004000020300103 else 0x30100600005030050200205))) >>> (20*z)) % 1048576
def r4 := links 3 3 7 graph3 graph4 incoming4 locate4

end Erdos23.N5.Tower.Data
