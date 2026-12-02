import Std

/-! Exact integral identities. S19 = 19 S for Long's tensor.
    D38 = 38 D for the rank-five Gram candidate D = S - (3/2) h ⊗ h.
    All pair indices here are actual matrix entries; no off-diagonal
    multiplicities enter the signed evaluations. -/
namespace Schlafli.Gauss

abbrev I := Fin 4
abbrev V := I → Int
def vec (a b c d : Int) (i : I) : Int :=
  match i.val with | 0 => a | 1 => b | 2 => c | _ => d

def h (i : I) : V := match i.val with
  | 0 => vec 3 2 0 1 | 1 => vec 2 4 0 0
  | 2 => vec 0 0 6 0 | _ => vec 1 0 0 1

def samples : List (Int × V) :=
  [(57, vec 1 1 1 1), (152, vec 1 1 1 0), (19, vec 1 1 (-3) 1),
   (38, vec (-1) (-1) 2 0), (38, vec 1 (-1) 1 1), (38, vec (-2) (-1) (-2) 1),
   (19, vec 1 (-2) 0 1), (-9, vec (-1) 0 0 1)]

def s19 (i j k l : I) : Int :=
  (samples.map fun (w,v) => w * v i * v j * v k * v l).sum

def d38 (i j k l : I) : Int := 2 * s19 i j k l - 57 * h i j * h k l

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

/-- With coordinate order 11,12,13,22,23,33 on the slice, the
    coefficients of 36 x are (0,6,-1,6,-3,-2). This verifies S x = h. -/
theorem normal_direction : ∀ i j : I,
    6 * s19 i j 0 1 - s19 i j 0 2 + 6 * s19 i j 1 1 -
      3 * s19 i j 1 2 - 2 * s19 i j 2 2 = 684 * h i j := by decide

theorem norm_numerator :
    6*h 0 1 - h 0 2 + 6*h 1 1 - 3*h 1 2 - 2*h 2 2 = 24 := by decide

/-- Exact curvature identities on all 256 ordered index choices.
    Divide both sides by 38 to recover sectional curvature -3/2 relative to h. -/
theorem gauss : ∀ i j k l : I,
    d38 i k j l - d38 i l j k =
      -57 * (h i k * h j l - h i l * h j k) := by decide

def det3 (a b c d e f : Int) := a*(d*f-e*e) - b*(b*f-c*e) + c*(b*e-c*d)

/-- The first three leading minors on the plane spanned by the first two
    coordinate vectors agree with 1331/38, 9150/19, 13212/19 for D. -/
theorem initial_plane :
    let a := d38 0 0 0 0
    let b := d38 0 0 0 1
    let c := d38 0 0 1 1
    let d := d38 0 1 0 1
    let e := d38 0 1 1 1
    let f := d38 1 1 1 1
    a = 1331 ∧ 19*(a*d-b*b) = 9150*38^2 ∧
      19*det3 a b c d e f = 13212*38^3 := by decide

def upperSlot (i j : I) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  match a with | 0 => b | 1 => 3+b | 2 => 5+b | _ => 6+b

def form (row : List Int) (i j : I) := row.getD (upperSlot i j) 0

def r₁ : List Int := [-4,3,-5,2,-4,-1,6,1,1,-1]
def r₂ : List Int := [7,0,11,4,7,7,0,5,-1,7]
def r₃ : List Int := [4,5,11,-4,0,11,0,-7,1,-1]
def r₄ : List Int := [21,14,16,-5,0,0,0,34,-4,7]
def r₅ : List Int := [37,38,0,-37,0,0,0,114,-76,-1]
def hRow : List Int := [3,2,0,1,4,0,0,6,0,1]

theorem h_row_description : ∀ i j : I, form hRow i j = h i j := by decide

def weightedRows : List (Int × List Int) :=
  [(5852,r₁),(1672,r₂),(4788,r₃),(627,r₄),(63,r₅)]

/-- 462*38=17556. Dividing by 17556 gives a Gram
    decomposition with five strictly positive rational weights. -/
theorem five_squares : ∀ i j k l : I, 462 * d38 i j k l =
    (weightedRows.map fun (w,r) => w * form r i j * form r k l).sum := by decide

def slice (r : List Int) : List Int :=
  ([0,1,2,4,5,7] : List Nat).map fun j => r.getD j 0

/-- Laplace expansion on row zero. All calls below are on square matrices. -/
def laplace : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, rows =>
    let row := rows.head!
    ((List.range (n+1)).map fun j =>
      (if j % 2 = 0 then (1 : Int) else -1) * row.getD j 0 *
        laplace n (rows.tail.map fun a => a.eraseIdx j)).sum

theorem noncharacteristic_slice :
    laplace 6 ([r₁,r₂,r₃,r₄,r₅,hRow].map slice) = -1064448 := by decide

/-- The four annihilating quadrics of Long, Proposition 4.2. These
    upper-triangular lists give matrix entries, not polynomial coefficients. -/
def qRows : List (List Int) :=
  [[-2,0,1,-1,2,-1,1,0,0,0], [-2,-1,0,-1,0,1,0,2,1,0],
   [-2,1,0,0,0,0,-1,0,0,2], [-100,16,33,-12,44,-22,0,14,0,0]]

def axes : List I := [0,1,2,3]
def frob (a b : List Int) : Int :=
  (axes.map fun i => (axes.map fun j => form a i j * form b i j).sum).sum

theorem common_annihilator :
    qRows.all (fun q => [r₁,r₂,r₃,r₄,r₅,hRow].all (fun s => frob q s == 0))
      = true := by decide

theorem quadrics_independent_minor :
    laplace 4 (qRows.map fun q => ([0,1,2,8] : List Nat).map (fun j => q.getD j 0))
      = 2 := by decide

/-- Twice the coordinate Hessian of g(x)=exp(3 xᵀ h x/4) h at zero.
    Here a,b are the derivative indices and i,j are the metric indices. -/
def dd2 (a b i j : I) := 3 * h a b * h i j

/-- Four times curvature in coordinates with vanishing first metric derivatives. -/
def curvature4 (i j k l : I) :=
  dd2 j k i l + dd2 i l j k - dd2 j l i k - dd2 i k j l

theorem matching_curvature_jet : ∀ i j k l : I,
    2*(d38 i k j l - d38 i l j k) = 19 * curvature4 i j k l := by decide

end Schlafli.Gauss

#print axioms Schlafli.Gauss.normal_direction
#print axioms Schlafli.Gauss.norm_numerator
#print axioms Schlafli.Gauss.gauss
#print axioms Schlafli.Gauss.initial_plane
#print axioms Schlafli.Gauss.h_row_description
#print axioms Schlafli.Gauss.five_squares
#print axioms Schlafli.Gauss.noncharacteristic_slice
#print axioms Schlafli.Gauss.common_annihilator
#print axioms Schlafli.Gauss.quadrics_independent_minor
#print axioms Schlafli.Gauss.matching_curvature_jet
