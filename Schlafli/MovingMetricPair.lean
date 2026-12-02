import Schlafli.MovingMetricIdentity

namespace Schlafli.MovingMetricPair
open ParameterVariation ThreeNewtonRemainder MovingMetricIdentity
noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Form := T →ₗ[ℝ] T →ₗ[ℝ] ℝ

def eucl (n : ℕ) : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dot
    (by intro a b c; simp [dot,add_mul,Finset.sum_add_distrib])
    (by intro c a b; simp [dot,Finset.mul_sum,mul_assoc])
    (by intro a b c; simp [dot,mul_add,Finset.sum_add_distrib])
    (by intro c a b; simp [dot,Finset.mul_sum,mul_left_comm])

def pairLin {n : ℕ} (L M : T →ₗ[ℝ] V n) : Form := (eucl n).compl₁₂ L M

/-- Bundled bilinear form for the true variation at one point. -/
def linearForm (s w b : ℝ) (U A : T →ₗ[ℝ] T) (V B : T →ₗ[ℝ] N) : Form :=
  let I₀ := LinearMap.id (R:=ℝ) (M:=T)
  let metric := pairLin I₀ I₀ + s • (pairLin I₀ U + pairLin U I₀ + pairLin V V + s • pairLin U U)
  let variation := pairLin I₀ A + pairLin A I₀ + (pairLin B V + s • pairLin A U) +
    (pairLin V B + s • pairLin U A)
  b • metric + (1+s*w) • variation

theorem linearForm_apply (s w b : ℝ) (u A : T → T) (v B : T → N) (x p q : T) :
    linearForm s w b (fderiv ℝ u x).toLinearMap (fderiv ℝ A x).toLinearMap
      (fderiv ℝ v x).toLinearMap (fderiv ℝ B x).toLinearMap p q =
    linearized s w b p q (rows u v x p) (rows u v x q) (rows A B x p) (rows A B x q) := rfl

private theorem swap {n : ℕ} (u v : V n) : dot u v = dot v u := by
  simp only [dot,mul_comm]

theorem symmetric (s w b : ℝ) (U A : T →ₗ[ℝ] T) (V B : T →ₗ[ℝ] N) (p q : T) :
    linearForm s w b U A V B p q = linearForm s w b U A V B q p := by
  change b*(dot p q+s*(dot p (U q)+dot (U p) q+dot (V p) (V q)+s*dot (U p) (U q)))+
    (1+s*w)*(dot p (A q)+dot (A p) q+(dot (B p) (V q)+s*dot (A p) (U q))+
      (dot (V p) (B q)+s*dot (U p) (A q))) = _
  rw [swap p q,swap p (U q),swap (U p) q,swap (V p) (V q),swap (U p) (U q),
      swap p (A q),swap (A p) q,swap (B p) (V q),swap (A p) (U q),
      swap (V p) (B q),swap (U p) (A q)]
  change _ = b*(dot q p+s*(dot q (U p)+dot (U q) p+dot (V q) (V p)+s*dot (U q) (U p)))+
    (1+s*w)*(dot q (A p)+dot (A q) p+(dot (B q) (V p)+s*dot (A q) (U p))+
      (dot (V q) (B p)+s*dot (U q) (A p)))
  ring

theorem basis_decompose (p : T) : ∑ i, p i • basis i = p := by
  funext j; classical simp [basis,Matrix.one_apply,Finset.sum_apply]

theorem reconstruct (Q : Form) (p q : T) :
    Q p q = ∑ i, ∑ j, Q (basis i) (basis j) * p i * q j := by
  calc
    _ = Q (∑ i, p i • basis i) (∑ j, q j • basis j) := by rw [basis_decompose,basis_decompose]
    _ = _ := by
      simp [map_sum,LinearMap.sum_apply,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
      rw [Finset.sum_comm]

/-- Six prescribed independent entries of the differential determine the
true derivative for every ordered pair of tangent vectors. -/
theorem all_directions {s : ℝ} {u A : T → T} {v B : T → N} {w b : T → ℝ} {x : T}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (e : Mat) (esym : ∀ i j, e i j = e j i)
    (h : ∀ i j : Fin 3, i ≤ j → HasDerivAt (fun t : ℝ =>
      ThreeParameterMap.reducedMap s (fun y => u y+t • A y) (fun y => v y+t • B y)
        (fun y => w y+t*b y) x (basis i) (basis j)) (e i j) 0)
    (p q : T) :
    HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s (fun y => u y+t • A y)
      (fun y => v y+t • B y) (fun y => w y+t*b y) x p q)
      (∑ i, ∑ j, e i j * p i * q j) 0 := by
  let Q := linearForm s (w x) (b x) (fderiv ℝ u x).toLinearMap (fderiv ℝ A x).toLinearMap
    (fderiv ℝ v x).toLinearMap (fderiv ℝ B x).toLinearMap
  have iden (i j : Fin 3) (hij : i ≤ j) : Q (basis i) (basis j) = e i j :=
    (actual_variation hu hA hv hB s w b (basis i) (basis j)).unique (h i j hij)
  have all (i j : Fin 3) : Q (basis i) (basis j) = e i j := by
    rcases le_total i j with hij|hji
    · exact iden i j hij
    · calc
        _ = Q (basis j) (basis i) := symmetric _ _ _ _ _ _ _ _ _
        _ = e j i := iden j i hji
        _ = e i j := esym j i
  have goal : Q p q = ∑ i, ∑ j, e i j * p i * q j := by
    rw [reconstruct Q p q]
    simp only [all]
  rw [← goal]
  exact actual_variation hu hA hv hB s w b p q

#print axioms all_directions
end
end Schlafli.MovingMetricPair

