import Schlafli.QuarticWitness
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option maxRecDepth 12000
set_option maxHeartbeats 0
abbrev Atom := Nat × Mono × Int
def plusM (e f : Mono) : Mono := ⟨e.x+f.x,e.y+f.y,e.z+f.z,e.w+f.w⟩
def sparseCell (i : Nat) (ec : Mono × Int) (r : Mono) : List Atom :=
  (cell r i ec).toList.map (fun t => (t.1,r,t.2))
where
  cell (r : Mono) (i : Nat) : Mono × Int → Option (Nat × Int)
    | (e,c) => do
      let v := exponent e i
      guard (v > 0)
      let f ← residual r (predAt e i)
      let ix := lexRank 6 f
      guard (ix < cols[i]!)
      return (starts[i]! + ix,(v:Int)*c)

def slots (i : Nat) := ((exponents 6).take cols[i]!).zipIdx
def denseCell (i : Nat) (ec : Mono × Int) (fm : Mono × Nat) : List Atom :=
  (cell i ec).toList.map (fun t => (starts[i]!+fm.2,plusM t.1 fm.1,t.2))
where
  cell (i : Nat) : Mono × Int → Option (Mono × Int)
    | (e,c) => if exponent e i > 0 then some (predAt e i,(exponent e i : Int)*c) else none

def leftRow (i : Nat) (ec : Mono × Int) := (exponents 9).flatMap (sparseCell i ec)
def rightRow (i : Nat) (ec : Mono × Int) := (slots i).flatMap (denseCell i ec)

def rowCheck (i : Nat) (t : Mono × Int) : Bool := leftRow i t == rightRow i t

end Schlafli.Characteristic.Reindex
