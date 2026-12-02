import Conformal49.MetricCoefficientBounds

/-! Homogeneous derivative estimates for the actual rectangular and pivot
rows. The algebra records separately the size of the prescribed tensor
and the size of the four auxiliary fields. -/
namespace Conformal49.MetricRowBounds
open Set Filter Metric Matrix PhysicalJetBounds ScaledJets MetricCoefficientBounds
open ReferenceNeighborhood (Jet jet)
open Schlafli Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

structure Bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set E) (f : E → Y) (n : ℕ) (Q A : ℝ) : Prop where
  smooth : ContDiffOn ℝ ord f U
  jets : ScaledJets.On U f n Q A

namespace Bound
variable {U : Set E} {n : ℕ} {Q A B : ℝ}

theorem enlarge {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → Y}
    (h : Bound U f n Q A) (qn : 0 ≤ Q) (ab : A ≤ B) : Bound U f n Q B :=
  ⟨h.smooth,ScaledJets.mono h.jets le_rfl qn ab⟩

theorem zero (qn : 0 ≤ Q) (an : 0 ≤ A) : Bound U (fun _ => (0:ℝ)) n Q A := by
  refine ⟨contDiffOn_const,?_⟩
  intro s _ x _
  simp only [iteratedFDeriv_zero_fun,Pi.zero_apply,norm_zero]
  exact mul_nonneg an (pow_nonneg qn s)

theorem append {m k : ℕ} (f : Fin m → E → ℝ) (g : Fin k → E → ℝ)
    (l : ∀ i, Bound U (f i) n Q A) (r : ∀ j, Bound U (g j) n Q A) (i : Fin (m+k)) :
    Bound U (fun x => Fin.append (fun j => f j x) (fun j => g j x) i) n Q A := by
  refine Fin.addCases (m := m) (n := k) (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using l j
  · simpa only [Fin.append_right] using r j

theorem mul {f g : E → ℝ} (p : Bound U f n Q A) (q : Bound U g n Q B) (uo : IsOpen U)
    (qn : 0 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B) : Bound U (fun x => f x*g x) n Q (2^n*A*B) :=
  ⟨p.smooth.mul q.smooth,ScaledJets.mul uo p.smooth q.smooth qn an bn p.jets q.jets⟩

theorem add {f g : E → ℝ} (p : Bound U f n Q A) (q : Bound U g n Q B) (uo : IsOpen U) :
    Bound U (fun x => f x+g x) n Q (A+B) :=
  ⟨p.smooth.add q.smooth,ScaledJets.add uo p.smooth q.smooth p.jets q.jets⟩

theorem sub {f g : E → ℝ} (p : Bound U f n Q A) (q : Bound U g n Q B) (uo : IsOpen U)
    (q1 : 1 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B) : Bound U (fun x => f x-g x) n Q (A+B) :=
  ⟨p.smooth.sub q.smooth,ScaledJets.sub uo p.smooth q.smooth q1 an bn p.jets q.jets⟩

theorem const_mul {f : E → ℝ} (p : Bound U f n Q A) (uo : IsOpen U) (c : ℝ) :
    Bound U (fun x => c*f x) n Q (‖c‖*A) :=
  ⟨contDiffOn_const.mul p.smooth,ScaledJets.const_mul uo p.smooth c p.jets⟩

theorem dot {k : ℕ} (uo : IsOpen U) {f g : Fin k → E → ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A) (bn : 0 ≤ B)
    (l : ∀ i, Bound U (f i) n Q A) (r : ∀ i, Bound U (g i) n Q B) :
    Bound U (fun x => ∑ i, f i x*g i x) n Q (k*(2^n*A*B)) := by
  have p (i : Fin k) := (l i).mul (r i) uo (zero_le_one.trans q1) an bn
  refine ⟨ContDiffOn.sum (fun i _ => (p i).smooth),?_⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    ScaledJets.sum uo (fun i x => f i x*g i x) (fun i => (p i).smooth) q1 (fun _ => 2^n*A*B)
      (fun _ => by positivity) (fun i => (p i).jets)

theorem direction {f : E → ℝ} (p : Bound U f (n+1) Q A) (uo : IsOpen U)
    (i : Fin 4) (qn : 0 ≤ Q) (an : 0 ≤ A) : Bound U (directional f i) n Q (A*Q) :=
  ⟨Schlafli.DirectionalJetWords.dir_smooth uo p.smooth _,ScaledJets.direction uo p.smooth (axis i)
    (by simp [axis,Pi.norm_single]) qn an p.jets⟩

end Bound

variable {G : E → W} {a : E → ℝ} {U : Set E} {n : ℕ} {Q C : ℝ}

private theorem rows (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U)
    (piv : ∀ x ∈ U, (pivot G x).det ≠ 0) (cap : Caps U G a n Q C) (i : Fin 4) (k : Fin 10) :
    Bound U (fun x => (remaining G x*(pivot G x)⁻¹) i k) n Q C := by
  refine ⟨elimination_smooth uo sg piv i k,?_⟩
  simpa only [value,Sum.elim_inl,Function.comp_def,ReferenceNeighborhood.rowMap_jet] using cap.entries (.inl (i,k))

private theorem pivots (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U)
    (piv : ∀ x ∈ U, (pivot G x).det ≠ 0) (cap : Caps U G a n Q C) (i k : Fin 10) :
    Bound U (fun x => (pivot G x)⁻¹ i k) n Q C := by
  rw [←inverse_entry G i k]
  exact ⟨physical_entry uo sg piv _,cap.entries _⟩

private theorem weighted {H : Tensor} (uo : IsOpen U) (sa : ContDiffOn ℝ ord a U) (ap : ∀ x ∈ U, a x ≠ 0)
    {B : ℝ} (q1 : 1 ≤ Q) (cn : 0 ≤ C) (bn : 0 ≤ B) (cap : Caps U G a n Q C)
    (data : ∀ i j, Bound U (fun x => H x i j) n Q B) (i j : Fin 4) :
    Bound U (fun x => H x i j/(2*a x)) n Q (2^n*C*B) := by
  have inv : Bound U (weight ∘ a) n Q C := ⟨(contDiffOn_const.mul sa).inv
    (fun x hx => mul_ne_zero (by norm_num) (ap x hx)),cap.inverseScale⟩
  have res := inv.mul (data i j) uo (zero_le_one.trans q1) cn bn
  simpa only [weight,Function.comp_apply,div_eq_inv_mul] using res

def forcingCost (n : ℕ) (C : ℝ) := 10*(2^n*C)*(2^n*C)+2^n*C

theorem forcing {H : Tensor} (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U)
    (piv : ∀ x ∈ U, (pivot G x).det ≠ 0) (sa : ContDiffOn ℝ ord a U) (ap : ∀ x ∈ U, a x ≠ 0)
    {B : ℝ} (q1 : 1 ≤ Q) (cn : 0 ≤ C) (bn : 0 ≤ B) (cap : Caps U G a n Q C)
    (data : ∀ i j, Bound U (fun x => H x i j) n Q B) (i : Fin 4) :
    Bound U (fun x => reducedForcing G a H x i) n Q (forcingCost n C*B) := by
  let D := 2^n*C*B
  have dn : 0 ≤ D := by dsimp [D]; positivity
  have w := weighted uo sa ap q1 cn bn cap data
  let z (j : Fin 10) (x : E) := Fin.append (0:E) (fun k => H x (sliceI k) (sliceJ k)/(2*a x)) j
  have zb (j : Fin 10) : Bound U (z j) n Q D :=
    Bound.append (fun (_ : Fin 4) _ => (0:ℝ)) (fun k x => H x (sliceI k) (sliceJ k)/(2*a x))
      (fun _ => Bound.zero (zero_le_one.trans q1) dn) (fun k => w (sliceI k) (sliceJ k)) j
  have dot := Bound.dot uo q1 cn dn (rows uo sg piv cap i) zb
  have res := dot.sub (w i 3) uo q1 (by positivity) dn
  have e : (10:ℝ)*(2^n*C*D)+D = forcingCost n C*B := by dsimp only [D,forcingCost]; ring
  exact e ▸ res

def velocityMap : (Fin 10 → ℝ) →L[ℝ] W := ReferenceOperator.targetMap.comp
  (ContinuousLinearMap.pi fun i : Fin 9 => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 10 => ℝ) i.castSucc)

def reconstructionCost (n : ℕ) (C : ℝ) := (‖velocityMap‖+2*(2^n*C))*(10*(2^n*C))*(1+2^n*C)

theorem velocity_bounds {H : Tensor} {u : Fin 4 → E → ℝ} (uo : IsOpen U) (sg : ContDiffOn ℝ ord G U)
    (piv : ∀ x ∈ U, (pivot G x).det ≠ 0) (sa : ContDiffOn ℝ ord a U) (ap : ∀ x ∈ U, a x ≠ 0)
    {A B : ℝ} (q1 : 1 ≤ Q) (cn : 0 ≤ C) (an : 0 ≤ A) (bn : 0 ≤ B) (cap : Caps U G a n Q C)
    (data : ∀ i j, Bound U (fun x => H x i j) n Q B) (aux : ∀ i, Bound U (u i) (n+1) Q A) :
    Bound U (fieldVelocity G u a H) n Q (reconstructionCost n C*(A*Q+B)) ∧
    Bound U (scaleVelocity G u a H) n Q (reconstructionCost n C*(A*Q+B)) := by
  let T := 2^n*C
  have tn : 0 ≤ T := mul_nonneg (by positivity) cn
  have qn := (zero_le_one.trans q1 : 0 ≤ Q)
  let D := A*Q+T*B
  have dn : 0 ≤ D := add_nonneg (mul_nonneg an qn) (mul_nonneg tn bn)
  have w := weighted uo sa ap q1 cn bn cap data
  have grad (i j : Fin 4) : Bound U (fun x => (directional (u i) j x+directional (u j) i x)/2) n Q (A*Q) := by
    have b := (((aux i).direction uo j qn an).add ((aux j).direction uo i qn an) uo).const_mul uo (1/2)
    have eq : ‖(1/2:ℝ)‖*(A*Q+A*Q) = A*Q := by rw [Real.norm_eq_abs,abs_of_nonneg (by norm_num)]; ring
    rw [eq] at b
    simpa only [one_div,div_eq_inv_mul,mul_one] using b
  have row2 (i j : Fin 4) : Bound U (fun x => secondSource u a H x i j) n Q D :=
    (grad i j).sub (w i j) uo q1 (mul_nonneg an qn) (mul_nonneg tn bn)
  have top (i : Fin 4) : Bound U (u i) n Q D := ⟨(aux i).smooth,ScaledJets.mono (aux i).jets (Nat.le_succ _) qn
    ((le_mul_of_one_le_right an q1).trans (le_add_of_nonneg_right (mul_nonneg tn bn)))⟩
  have packed (k : Fin 10) : Bound U (fun x => pivotSource u a H x k) n Q D :=
    Bound.append u (fun j x => secondSource u a H x (sliceI j) (sliceJ j)) top
      (fun j => row2 (sliceI j) (sliceJ j)) k
  let Z := (10:ℝ)*(T*D)
  have zn : 0 ≤ Z := mul_nonneg (by norm_num) (mul_nonneg tn dn)
  have z (k : Fin 10) : Bound U (fun x => packedVelocity G u a H x k) n Q Z :=
    Bound.dot uo q1 cn dn (pivots uo sg piv cap k) packed
  have sz : ContDiffOn ℝ ord (packedVelocity G u a H) U := contDiffOn_pi.mpr fun k => (z k).smooth
  have jz := ScaledJets.tuple uo (fun k x => packedVelocity G u a H x k) (fun k => (z k).smooth)
    q1 zn (fun k => (z k).jets)
  have v : Bound U (fieldVelocity G u a H) n Q (‖velocityMap‖*Z) :=
    ⟨velocityMap.contDiff.comp_contDiffOn sz,ScaledJets.post uo sz velocityMap jz⟩
  have ba : Bound U a n Q C := ⟨sa,cap.scale⟩
  have b := (ba.mul (z (Fin.last 9)) uo qn cn zn).const_mul uo (-2)
  have eq : ‖(-2:ℝ)‖*(2^n*C*Z) = (2*T)*Z := by norm_num [Real.norm_eq_abs]; dsimp only [T]; ring
  rw [eq] at b
  have beta : Bound U (scaleVelocity G u a H) n Q ((2*T)*Z) := by
    unfold scaleVelocity
    simpa only [mul_assoc] using b
  have size : D ≤ (1+T)*(A*Q+B) := by
    dsimp only [D]; nlinarith only [bn,mul_nonneg tn (mul_nonneg an qn)]
  have fit : (‖velocityMap‖+2*T)*Z ≤ reconstructionCost n C*(A*Q+B) := by
    calc
      _ = ((‖velocityMap‖+2*T)*(10*T))*D := by dsimp only [Z]; ring
      _ ≤ ((‖velocityMap‖+2*T)*(10*T))*((1+T)*(A*Q+B)) := mul_le_mul_of_nonneg_left size
        (mul_nonneg (add_nonneg velocityMap.opNorm_nonneg (by positivity)) (by positivity))
      _ = _ := by dsimp only [reconstructionCost,T]; ring
  exact ⟨v.enlarge qn ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) zn).trans fit),
    beta.enlarge qn ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left velocityMap.opNorm_nonneg) zn).trans fit)⟩

end
end Conformal49.MetricRowBounds
