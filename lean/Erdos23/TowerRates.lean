import Erdos23.TowerRoute

/-! Tests involving seven, eight and nine positions. The tables of prefix
costs are checked on every independent mask. -/
namespace Erdos23.N5.Tower

def lit (edge c d : Bool) : Int := if edge && (c == d) then 1 else 0

structure Dye where
  w : Nat
  base : Nat
  outside : Nat

def Dye.center (d : Dye) (g : Nat → Nat → Bool) : Int :=
  ((List.range 7).map fun i =>
    ((List.range 7).map fun j => lit (g i j) (d.base.testBit i) (d.base.testBit j)).sum).sum

def Dye.links (d : Dye) (s : Nat) : Int :=
  ((List.range 7).map fun i =>
    lit (s.testBit i) (d.base.testBit i) (d.outside.testBit s)).sum

def Dye.front (d : Dye) (g : Nat → Nat → Bool) (s : Nat) : Int :=
  (d.w : Int)*(d.center g - 52 + 36*d.links s)

def Dye.back (d : Dye) (s t : Nat) : Int :=
  if d.outside.testBit s == d.outside.testBit t then (306:Int)*d.w else 0

def Dye.score (d : Dye) (g : Nat → Nat → Bool) (s t : Nat) (e : Bool) : Int :=
  (d.w : Int)*(d.center g - 52 + 36*d.links s +
    306*lit e (d.outside.testBit s) (d.outside.testBit t))

def scalar (r s : Nat) : Int := (((r >>> (40*s)) % 1099511627776 : Nat) : Int) - 549755813888

def charge (a : Nat) : Int := (a : Int) - 39614081257132168796771975168

structure Test7 where
  dyes : List Dye
  singles : List Nat
  constants : Nat

def Test7.start (r : Test7) (s : Nat) : Int := charge (digit r.constants s)

def Test7.ok (r : Test7) (g s : Nat) : Bool :=
  !(eligible 7 g s) ||
    (r.start s == (r.dyes.map fun d => d.front (graph g) s).sum)

def Test7.cost (r : Test7) (s t : Nat) : Int :=
  r.start s +
    (if t%2 == 1 then (r.dyes.map fun d => d.back s (t/2)).sum else 0) +
    (r.singles.map fun a =>
      let x := scalar a s
      18*x*(x+17*scalar a (t/2))).sum

structure Fees where
  rules : Nat → Test7
  count : Nat → Nat
  rows : Nat → Nat → Nat

def Fees.atSeven (f : Fees) (i s t : Nat) : Int :=
  (digit (f.rows i s) t : Int) - (f.count i : Int)*RowBias + (f.rules i).cost s t

def Fees.atEight (f : Fees) (L : List Link) (w : Nat) : Int :=
  (L.map fun a => f.atSeven a.src a.s (relabel a.idx w 8)).sum

def ceiling8 (allow : Nat → Nat) (i w : Nat) : Int := charge (digit (allow i) w)

def bound8 (f : Fees) (G : Nat → Nat) (L : Nat → List Link)
    (allow : Nat → Nat) (i w : Nat) : Bool :=
  !(eligible 8 (G i) w) || (f.atEight (L i) w == ceiling8 allow i w)

def finish9 (L : Nat → List Link) (allow : Nat → Nat) (j : Nat) : Int :=
  ((L j).map fun a => ceiling8 allow a.src a.s).sum

def negative9 (L : Nat → List Link) (allow : Nat → Nat) (j : Nat) : Bool :=
  decide (finish9 L allow j < 0)

def allAt (n : Nat) (p : Nat → Nat → Bool) (i : Nat) : Bool := (List.range n).all (p i)

end Erdos23.N5.Tower
