import Conformal49.LongThreeInitial
import Schlafli.FourDimSeed

/-! Transport the five certified second fundamental forms into the
ordered orthonormal frame of the analytic reference metric. -/
namespace Conformal49.ReferenceFrame
noncomputable section
open LongGram
open Schlafli (metricLine)
open Schlafli.RealGauss (B SymForm)
open Schlafli.FourDimSeed (frame)

abbrev X := Vec 4
def basis (i : Fin 4) : X := Pi.single i 1
def col (A : SymForm) (i : Fin 4) : X := fun k => A k i
def bil (C : SymForm) (x y : X) := x ⬝ᵥ C.mulVec y
def normal (x y : X) : Vec 5 := fun a => bil (B a) x y
def transformed (i j : Fin 4) : Vec 5 := normal (col frame i) (col frame j)

theorem congr_entry (A C : SymForm) (i j : Fin 4) :
    (A.transpose * C * A) i j = bil C (col A i) (col A j) := by
  rw [Matrix.mul_assoc]; rfl

@[simp] private theorem bil_add_left (C : SymForm) (x y z : X) : bil C (x+y) z = bil C x z + bil C y z := by
  simp [bil,add_dotProduct]
@[simp] private theorem bil_add_right (C : SymForm) (x y z : X) : bil C x (y+z) = bil C x y + bil C x z := by
  simp [bil,Matrix.mulVec_add,dotProduct_add]
@[simp] private theorem bil_smul_left (C : SymForm) (k : ℝ) (x y : X) : bil C (k • x) y = k * bil C x y := by
  simp [bil,smul_dotProduct]
@[simp] private theorem bil_smul_right (C : SymForm) (k : ℝ) (x y : X) : bil C x (k • y) = k * bil C x y := by
  simp [bil,Matrix.mulVec_smul,dotProduct_smul]
@[simp] private theorem normal_add_left (x y z : X) : normal (x+y) z = normal x z + normal y z :=
  funext fun a => bil_add_left (B a) x y z
@[simp] private theorem normal_add_right (x y z : X) : normal x (y+z) = normal x y + normal x z :=
  funext fun a => bil_add_right (B a) x y z
@[simp] private theorem normal_smul_left (k : ℝ) (x y : X) : normal (k • x) y = k • normal x y :=
  funext fun a => bil_smul_left (B a) k x y
@[simp] private theorem normal_smul_right (k : ℝ) (x y : X) : normal x (k • y) = k • normal x y :=
  funext fun a => bil_smul_right (B a) k x y

@[simp] private theorem basis_bil (C : SymForm) (i j : Fin 4) : bil C (basis i) (basis j) = C i j := by
  simp [bil,basis,Matrix.mulVec_single_one,single_dotProduct]
private def error (x y z w : X) : ℝ :=
  normal x z ⬝ᵥ normal y w - normal x w ⬝ᵥ normal y z -
    (-3/2)*(bil metricLine x z*bil metricLine y w - bil metricLine x w*bil metricLine y z)

private theorem basis_zero {f : X → ℝ} (add : ∀ x y, f (x+y) = f x + f y)
    (smul : ∀ (c : ℝ) x, f (c • x) = c * f x) (van : ∀ i, f (basis i) = 0) (x : X) : f x = 0 := by
  let L : X →ₗ[ℝ] ℝ := ⟨⟨f,add⟩,smul⟩
  have e : ∑ i, x i • basis i = x := by
    funext j
    simp [basis,Pi.single_apply,Finset.sum_apply]
  calc
    f x = L (∑ i, x i • basis i) := congrArg f e.symm
    _ = 0 := by simp only [map_sum,map_smul,show ∀ i, L (basis i) = 0 from van,smul_zero,Finset.sum_const_zero]

private theorem on_vectors (x y z w : X) : error x y z w = 0 := by
  apply basis_zero (f:=fun v => error v y z w)
  · intro u v
    simp only [error,normal_add_left,normal_add_right,bil_add_left,bil_add_right,add_dotProduct,dotProduct_add]
    ring
  · intro c v
    simp only [error,normal_smul_left,normal_smul_right,bil_smul_left,bil_smul_right,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  intro i
  apply basis_zero (f:=fun v => error (basis i) v z w)
  · intro u v
    simp only [error,normal_add_left,normal_add_right,bil_add_left,bil_add_right,add_dotProduct,dotProduct_add]
    ring
  · intro c v
    simp only [error,normal_smul_left,normal_smul_right,bil_smul_left,bil_smul_right,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  intro j
  apply basis_zero (f:=fun v => error (basis i) (basis j) v w)
  · intro u v
    simp only [error,normal_add_left,normal_add_right,bil_add_left,bil_add_right,add_dotProduct,dotProduct_add]
    ring
  · intro c v
    simp only [error,normal_smul_left,normal_smul_right,bil_smul_left,bil_smul_right,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  intro k
  apply basis_zero (f:=fun v => error (basis i) (basis j) (basis k) v)
  · intro u v
    simp only [error,normal_add_left,normal_add_right,bil_add_left,bil_add_right,add_dotProduct,dotProduct_add]
    ring
  · intro c v
    simp only [error,normal_smul_left,normal_smul_right,bil_smul_left,bil_smul_right,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  intro l
  simp only [error,normal,dotProduct,basis_bil]
  exact sub_eq_zero.mpr (Schlafli.FourDimSeed.seedGauss i j k l)

theorem metric_in_frame (i j : Fin 4) : bil metricLine (col frame i) (col frame j) = (1 : SymForm) i j :=
  (congr_entry frame metricLine i j).symm.trans (congrFun (congrFun Schlafli.FourDimSeed.frame_gram i) j)

theorem gauss (i j k l : Fin 4) : transformed i k ⬝ᵥ transformed j l - transformed i l ⬝ᵥ transformed j k =
    (-3/2 : ℝ) * ((1 : SymForm) i k * (1 : SymForm) j l - (1 : SymForm) i l * (1 : SymForm) j k) := by
  have h := on_vectors (col frame i) (col frame j) (col frame k) (col frame l)
  simpa only [error,metric_in_frame,sub_eq_zero,transformed] using h

theorem transformed_sym (i j : Fin 4) : transformed i j = transformed j i := by
  funext a
  have b : (B a).transpose = B a := by
    ext k l
    exact Schlafli.RealGauss.B_symm a l k
  have H : (frame.transpose * B a * frame).transpose = frame.transpose * B a * frame := by
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,b,Matrix.mul_assoc]
  exact (congr_entry frame (B a) i j).symm.trans
    ((congrFun (congrFun H j) i).trans (congr_entry frame (B a) j i))

end
end Conformal49.ReferenceFrame
