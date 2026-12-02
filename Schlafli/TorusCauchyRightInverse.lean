import Schlafli.RealCauchyRightInverse
import Schlafli.PhysicalGalerkin
import Schlafli.SmoothGalerkinLimitSolution
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace Schlafli.TorusCauchyRightInverse
open Set PhysicalGalerkin RealCauchyRightInverse ThreeMovingPencil MovingEvolution
noncomputable section

def sliceRhs (A : Fin 2 → Block) (B : Block) (g V : Comps → Field)
    (Y : Fin 2 → Comps → Field) (i : Comps) : Field :=
  (∑ j, (B i j*V j+(A 0 i j*Y 0 j+A 1 i j*Y 1 j)))+g i

/-- Transfer an actual closed-slab PDE in continuous torus functions and its two
spatial derivatives to the three local geometric rows. At this point only local
values of the real coefficient matrices and the source must agree. -/
theorem torus_rows (U : SpaceTime → Z) (V : ℝ → Comps → Field) (q : SpaceTime)
    {S : Set ℝ} (hq : q.1 ∈ S) (z : Jet) (H : J3)
    (A : Fin 2 → Block) (B : Block) (g : Comps → Field) (Y : Fin 2 → Comps → Field)
    (agree : ∀ t ∈ S, ∀ x y i, U (t,x,y) i = V t i (point x y))
    (timeEq : ∀ i, HasDerivWithinAt (fun t => V t i)
      (sliceRhs A B g (V q.1) Y i) S q.1)
    (spat : ∀ i, HasDerivAt (fun r => V q.1 i (point r q.2.2)) (Y 0 i (point q.2.1 q.2.2)) q.2.1 ∧
      HasDerivAt (fun r => V q.1 i (point q.2.1 r)) (Y 1 i (point q.2.1 q.2.2)) q.2.2)
    (ax : ∀ i j, A 0 i j (point q.2.1 q.2.2) = (normalized z (1,0) i j : ℂ))
    (ay : ∀ i j, A 1 i j (point q.2.1 q.2.2) = (normalized z (0,1) i j : ℂ))
    (lower : ∀ i j, B i j (point q.2.1 q.2.2) = (zeroth z i j : ℂ))
    (sourceVal : ∀ i, g i (point q.2.1 q.2.2) = (source z H i : ℂ)) :
    HasDerivWithinAt (fun t => U (t,q.2)) (rowRhs U z H q) S q.1 := by
  have yy : HasDerivAt (fun r => U (q.1,r,q.2.2)) (fun i => Y 0 i (point q.2.1 q.2.2)) q.2.1 := by
    apply hasDerivAt_pi.mpr; intro i
    have eq : (fun r => U (q.1,r,q.2.2) i) = fun r => V q.1 i (point r q.2.2) :=
      funext (fun r => agree _ hq r q.2.2 i)
    rw [eq]; exact (spat i).1
  have zz : HasDerivAt (fun r => U (q.1,q.2.1,r)) (fun i => Y 1 i (point q.2.1 q.2.2)) q.2.2 := by
    apply hasDerivAt_pi.mpr; intro i
    have eq : (fun r => U (q.1,q.2.1,r) i) = fun r => V q.1 i (point q.2.1 r) :=
      funext (fun r => agree _ hq q.2.1 r i)
    rw [eq]; exact (spat i).2
  apply hasDerivWithinAt_pi.mpr; intro i
  let evaluation := (ContinuousMap.evalCLM ℝ (point q.2.1 q.2.2) : Field →L[ℝ] ℂ)
  have tt := evaluation.hasFDerivAt.comp_hasDerivWithinAt q.1 (timeEq i)
  have h : HasDerivWithinAt (fun r => U (r,q.2) i)
      (evaluation (sliceRhs A B g (V q.1) Y i)) S q.1 :=
    tt.congr_of_mem (fun r hr => agree r hr q.2.1 q.2.2 i) hq
  refine h.congr_deriv ?_
  change (sliceRhs A B g (V q.1) Y i) (point q.2.1 q.2.2) = _
  simp only [sliceRhs,ContinuousMap.add_apply,ContinuousMap.sum_apply,ContinuousMap.mul_apply,
    lower,ax,ay,sourceVal,rowRhs,dy,dz,yy.deriv,zz.deriv]
  simp_rw [agree _ hq]

/-- Backward time on the original chart from a forward equation in the reflected time
variable. The negative derivative of the reflected solution cancels the time reversal. -/
theorem reflect_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : ℝ → E) (R : E) (a t : ℝ)
    (der : HasDerivWithinAt V (-R) (Icc (0:ℝ) a) (-t)) :
    HasDerivWithinAt (fun s : ℝ => V (-s)) R (Icc (-a) 0) t := by
  have h : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Icc (-a) 0) t :=
    (hasDerivAt_id t).neg.hasDerivWithinAt
  have hm : MapsTo (fun s : ℝ => -s) (Icc (-a) 0) (Icc 0 a) :=
    fun s hs => ⟨neg_nonneg.mpr hs.2,by simpa only [neg_neg] using neg_le_neg hs.1⟩
  have e := der.scomp t h hm
  simpa [Function.comp_def] using e

/-- The entire original sup-norm ball stays in the spacetime box. The constants are
the exact absolute row sums of the nonorthogonal change of coordinates. -/
theorem observation_ball {R : ℝ} {x : ParameterVariation.T} (hx : x ∈ Metric.ball 0 R) :
    |(observation x).1| < 3*R ∧ |(observation x).2.1| < 2*R ∧ |(observation x).2.2| < 2*R := by
  have hn : ‖x‖ < R := by simpa [Metric.mem_ball,dist_zero_right] using hx
  have c (i : Comps) : |x i| < R :=
    (show |x i| ≤ ‖x‖ from norm_le_pi_norm x i).trans_lt hn
  change |x 0 + x 1 + x 2| < 3*R ∧ |x 0-x 2| < 2*R ∧ |x 1-x 2| < 2*R
  obtain ⟨a0,b0⟩ := abs_lt.mp (c 0)
  obtain ⟨a1,b1⟩ := abs_lt.mp (c 1)
  obtain ⟨a2,b2⟩ := abs_lt.mp (c 2)
  simp only [abs_lt]; constructor <;> constructor <;> first | linarith | constructor <;> linarith

def shift (U : SpaceTime → Z) (a : SpaceTime) (p : SpaceTime) := U (p+a)

theorem translate_evolution (U : SpaceTime → Z) (q a : SpaceTime) (z : Jet) (H : J3)
    (ev : Evolves U z H (q+a)) : Evolves (shift U a) z H q := by
  have ht : dt (shift U a) q = dt U (q+a) :=
    deriv_comp_add_const (fun t => U (t,q.2+a.2)) a.1 q.1
  have hx : dy (shift U a) q = dy U (q+a) :=
    deriv_comp_add_const (fun t => U (q.1+a.1,t,q.2.2+a.2.2)) a.2.1 q.2.1
  have hy : dz (shift U a) q = dz U (q+a) :=
    deriv_comp_add_const (fun t => U (q.1+a.1,q.2.1+a.2.1,t)) a.2.2 q.2.2
  unfold Evolves
  rw [ht,hx,hy]
  exact ev

open ParameterVariation MovingMetricIdentity CauchyToMetric

/-- Place the complete ball inside a single forward periodic strip before solving;
no time reflection or smoothing across artificial interfaces is then needed. -/
theorem translated_solve_on {s : ℝ} {u : T → T} {v : T → N} {w : T → ℝ} {e : T → J3}
    {D : Set T} {Ω : Set SpaceTime} (op : IsOpen D) (opΩ : IsOpen Ω) (a : SpaceTime)
    (maps : MapsTo (fun x => observation x+a) D Ω)
    (hu : ContDiffOn ℝ Inf u D) (hv : ContDiffOn ℝ Inf v D)
    (hw : ContDiffOn ℝ Inf w D) (he : ∀ i j, ContDiffOn ℝ Inf (fun x => e x i j) D)
    (es : ∀ x ∈ D, ∀ i j, e x i j=e x j i)
    (ha : ∀ x ∈ D, 0 < 1+s*w x) (hp : ∀ x ∈ D, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ D, 4 < (ThreeMovingPencil.time (actualJet s u v x)).det)
    (U : SpaceTime → Z) (hU : ContDiffOn ℝ Inf U Ω) {l r : ℝ} (hlr : l < r)
    (slab : ∀ x ∈ D, (observation x+a).1 ∈ Icc l r)
    (pde : ∀ x ∈ D, let q := observation x+a
      HasDerivWithinAt (fun t => U (t,q.2))
        (rowRhs U (actualJet s u v x) (PhysicalRightInverse.datum s w e x) q) (Icc l r) q.1) :
    let b := state s u v (realSolution (shift U a)) (PhysicalRightInverse.datum s w e)
    (∀ i, ContDiffOn ℝ Inf (fun x => b x i) D) ∧ ∀ x ∈ D, ∀ p q : T,
      HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
        (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i, ∑ j, e x i j*p i*q j) 0 := by
  let W := (fun y => spacetime y+a) ⁻¹' Ω
  have ca : ContDiff ℝ Inf (fun y => spacetime y+a) := spacetime.contDiff.add contDiff_const
  have hreal : ContDiffOn ℝ Inf (realSolution (shift U a)) W :=
    RealCauchyRightInverse.reVec.contDiff.comp_contDiffOn (hU.comp ca.contDiffOn (fun _ h => h))
  apply PhysicalRightInverse.solve_metric_on (W:=W) op (opΩ.preimage ca.continuous) maps hu hv hreal hw he es ha hp ht
  intro x hx
  have hloc := hU.contDiffAt (opΩ.mem_nhds (maps hx))
  have hdiff := hloc.differentiableAt (by simp [CauchyToMetric.Inf])
  have mapDiff : DifferentiableAt ℝ (fun p : SpaceTime => p+a) (observation x) :=
    differentiableAt_id.add (differentiableAt_const a)
  have diffshift : DifferentiableAt ℝ (shift U a) (observation x) :=
    hdiff.comp (observation x) mapDiff
  exact real_evolves diffshift (translate_evolution U _ a _ _
    (evolves_slab hdiff hlr (slab x hx) _ _ (pde x hx)))

def center : SpaceTime := (1/2,1/2,1/2)

theorem centered_ball {R : ℝ} (hR : R ≤ 1/6) {x : T} (hx : x ∈ Metric.ball 0 R) :
    (observation x+center).1 ∈ Ioo (0:ℝ) 1 ∧ (observation x+center).2.1 ∈ Ioo (0:ℝ) 1 ∧
      (observation x+center).2.2 ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨t,y,z⟩ := observation_ball hx
  obtain ⟨t₀,t₁⟩ := abs_lt.mp t
  obtain ⟨y₀,y₁⟩ := abs_lt.mp y
  obtain ⟨z₀,z₁⟩ := abs_lt.mp z
  simp only [center,Prod.fst_add,Prod.snd_add,Set.mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitSolution

/-- The actual complex field produced by the Galerkin limit, lifted through the unit
torus covering map and the closed-slab time parameter. -/
def representative {a b : ℝ} (ab : a ≤ b) (V : Comps → Slab a b) (q : SpaceTime) : Z :=
  fun i => slice ab (V i) q.1 (point q.2.1 q.2.2)

theorem galerkin_rows {a b : ℝ} (ab : a ≤ b)
    (A : Fin 2 → Comps → Comps → Slab a b) (B : Comps → Comps → Slab a b)
    (g V : Comps → Slab a b) (Y : Fin 2 → Comps → Slab a b)
    (timeEq : ∀ i t, t ∈ Icc a b → HasDerivWithinAt (slice ab (V i))
      (slice ab (Rhs A B g V Y i) t) (Icc a b) t)
    (spaceEq : ∀ i (t : Time a b) x y,
      HasDerivAt (fun r => V i (t,point r y)) (Y 0 i (t,point x y)) x ∧
      HasDerivAt (fun r => V i (t,point x r)) (Y 1 i (t,point x y)) y)
    (q : SpaceTime) (hq : q.1 ∈ Icc a b) (z : Jet) (H : J3)
    (ax : ∀ i j, representative ab (A 0 i) q j = (ThreeMovingPencil.normalized z (1,0) i j : ℂ))
    (ay : ∀ i j, representative ab (A 1 i) q j = (ThreeMovingPencil.normalized z (0,1) i j : ℂ))
    (lower : ∀ i j, representative ab (B i) q j = (zeroth z i j : ℂ))
    (sourceVal : ∀ i, representative ab g q i = (source z H i : ℂ)) :
    HasDerivWithinAt (fun t => representative ab V (t,q.2))
      (rowRhs (representative ab V) z H q) (Icc a b) q.1 := by
  apply torus_rows (representative ab V) (fun t i => slice ab (V i) t) q hq z H
    (fun j i k => slice ab (A j i k) q.1) (fun i k => slice ab (B i k) q.1)
    (fun i => slice ab (g i) q.1) (fun j i => slice ab (Y j i) q.1)
    (fun _ _ _ _ _ => rfl) _ (fun i => spaceEq i (projIcc a b ab q.1) q.2.1 q.2.2)
    ax ay lower sourceVal
  intro i
  apply (timeEq i q.1 hq).congr_deriv
  ext x
  simp only [sliceRhs, Rhs, slice,ContinuousMap.curry_apply,ContinuousMap.sum_apply,
    ContinuousMap.add_apply,ContinuousMap.mul_apply]

def cube : Set SpaceTime := Ioo 0 1 ×ˢ (Ioo 0 1 ×ˢ Ioo 0 1)
abbrev UnitSlab := Slab 0 1
def readSlab (V : Comps → UnitSlab) := representative (by norm_num : (0:ℝ)≤1) V

/-- An actual smooth representative of the limiting cylindrical evolution reconstructs
the six metric-correction components on the whole original ball. All comparisons
with the geometric equations are coefficient and source values on that ball. -/
theorem solve_galerkin_ball {s R : ℝ} (rsmall : R ≤ 1/6)
    {u : T → T} {v : T → N} {w : T → ℝ} {e : T → J3}
    (hu : ContDiffOn ℝ CauchyToMetric.Inf u (Metric.ball 0 R))
    (hv : ContDiffOn ℝ CauchyToMetric.Inf v (Metric.ball 0 R))
    (hw : ContDiffOn ℝ CauchyToMetric.Inf w (Metric.ball 0 R))
    (he : ∀ i j, ContDiffOn ℝ CauchyToMetric.Inf (fun x => e x i j) (Metric.ball 0 R))
    (es : ∀ x ∈ Metric.ball 0 R, ∀ i j, e x i j=e x j i)
    (ha : ∀ x ∈ Metric.ball 0 R, 0 < 1+s*w x)
    (hp : ∀ x ∈ Metric.ball 0 R, 2 < (pivot (actualJet s u v x)).det)
    (ht : ∀ x ∈ Metric.ball 0 R, 4 < (ThreeMovingPencil.time (actualJet s u v x)).det)
    (A : Fin 2 → Comps → Comps → UnitSlab) (B : Comps → Comps → UnitSlab)
    (g V : Comps → UnitSlab) (Y : Fin 2 → Comps → UnitSlab)
    (smooth : ContDiffOn ℝ CauchyToMetric.Inf (readSlab V) cube)
    (timeEq : ∀ i t, t ∈ Icc (0:ℝ) 1 → HasDerivWithinAt
      (slice (by norm_num) (V i)) (slice (by norm_num) (Rhs A B g V Y i) t) (Icc 0 1) t)
    (spaceEq : ∀ i (t : Time 0 1) x y,
      HasDerivAt (fun r => V i (t,point r y)) (Y 0 i (t,point x y)) x ∧
      HasDerivAt (fun r => V i (t,point x r)) (Y 1 i (t,point x y)) y)
    (ax : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (A 0 i) (observation x+center) j =
      (ThreeMovingPencil.normalized (actualJet s u v x) (1,0) i j : ℂ))
    (ay : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (A 1 i) (observation x+center) j =
      (ThreeMovingPencil.normalized (actualJet s u v x) (0,1) i j : ℂ))
    (lower : ∀ x ∈ Metric.ball 0 R, ∀ i j, readSlab (B i) (observation x+center) j =
      (zeroth (actualJet s u v x) i j : ℂ))
    (sourceVal : ∀ x ∈ Metric.ball 0 R, ∀ i, readSlab g (observation x+center) i =
      (source (actualJet s u v x) (PhysicalRightInverse.datum s w e x) i : ℂ)) :
    let b := state s u v (realSolution (shift (readSlab V) center)) (PhysicalRightInverse.datum s w e)
    (∀ i, ContDiffOn ℝ CauchyToMetric.Inf (fun x => b x i) (Metric.ball 0 R)) ∧
      ∀ x ∈ Metric.ball 0 R, ∀ p q : T,
      HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
        (fun y => u y+t • hor (b y)) (fun y => v y+t • vert (b y))
        (fun y => w y+t*(-2*(1+s*w y)*b y (.inr 2))) x p q)
        (∑ i, ∑ j, e x i j*p i*q j) 0 := by
  have hq : MapsTo (fun x => observation x+center) (Metric.ball 0 R) cube :=
    fun _ hx => centered_ball rsmall hx
  have slab : ∀ x ∈ Metric.ball 0 R, (observation x+center).1 ∈ Icc (0:ℝ) 1 :=
    fun x hx => ⟨(hq hx).1.1.le,(hq hx).1.2.le⟩
  apply translated_solve_on Metric.isOpen_ball (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
    center hq hu hv hw he es ha hp ht (readSlab V) smooth (by norm_num : (0:ℝ)<1) slab
  intro x hx
  exact galerkin_rows (by norm_num) A B g V Y timeEq spaceEq _ (slab x hx) _ _
    (ax x hx) (ay x hx) (lower x hx) (sourceVal x hx)

#print axioms solve_galerkin_ball
#print axioms galerkin_rows
#print axioms translated_solve_on
#print axioms centered_ball
#print axioms observation_ball
#print axioms torus_rows
#print axioms reflect_closed
end
end Schlafli.TorusCauchyRightInverse
