import Conformal49.LongThreeInitial

/-! Cauchy data for a three-dimensional analytic metric in the adapted
coordinates of Long's cubic normalization. The five prescribed functions
are its two mixed entries and its three first-kind Christoffel symbols. -/
namespace Conformal49.LongThreeMetric
noncomputable section
open Set Filter Schlafli.DirectionalJetWords LongGram LongSurfaceCK
open LongSurfaceEvolution LongThreeInitial
open scoped ContDiff Topology

abbrev Z := D × ℝ
def axis (i : Fin 2) : D := ![dx,dt] i
def pair (j : Fin 3) : Fin 2 × Fin 2 := ![(0,0),(0,1),(1,1)] j
def sp (i : Fin 2) : Z := (axis i,0)
def t : Z := (0,1)

structure Ambient where
  tangent : Fin 2 → Fin 2 → Z → ℝ
  mixed : Fin 2 → Z → ℝ
  transverse : Z → ℝ

def Ambient.gamma (g : Ambient) (i j : Fin 2) :=
  LongShear.gamma (g.tangent i j) (g.mixed i) (g.mixed j) (axis i) (axis j)
def trace (f : Z → ℝ) (x : D) := f (x,0)

def Ambient.slice (g : Ambient) : Metric :=
  ⟨trace (g.tangent 0 0),trace (g.tangent 0 1),trace (g.tangent 1 1)⟩
def Ambient.data (g : Ambient) (x : D) : Vec 5 :=
  ![trace (g.mixed 0) x,trace (g.mixed 1) x,trace (g.gamma 0 0) x,
    trace (g.gamma 0 1) x,trace (g.gamma 1 1) x]

/-- The metric is written in coordinates with g(0)=I and dg(0)=0. -/
structure Normalized (g : Ambient) : Prop where
  tangentA : ∀ i j, AnalyticAt ℝ (g.tangent i j) 0
  mixedA : ∀ i, AnalyticAt ℝ (g.mixed i) 0
  transverseA : AnalyticAt ℝ g.transverse 0
  tangent0 : ∀ i j, g.tangent i j 0 = if i = j then 1 else 0
  mixed0 : ∀ i, g.mixed i 0 = 0
  transverse0 : g.transverse 0 = 1
  tangentD : ∀ i j, fderiv ℝ (g.tangent i j) 0 = 0
  mixedD : ∀ i, fderiv ℝ (g.mixed i) 0 = 0
  transverseD : fderiv ℝ g.transverse 0 = 0

structure Adapted {m : ℕ} (g : Ambient) (B K L P Q : Vec m) : Prop where
  normal : Normalized g
  tangentialGauss : g.slice.curvature 0 = B ⬝ᵥ L - K ⬝ᵥ K
  mixedJet : ∀ j : Fin 3, ∀ a : Fin 2, dir (sp a) (g.gamma (pair j).1 (pair j).2) 0 =
    (![B,K,L] j) ⬝ᵥ (![P,Q] a)

private def incl : D →L[ℝ] Z := (ContinuousLinearMap.id ℝ D).prod 0

theorem traceA {f : Z → ℝ} (ha : AnalyticAt ℝ f 0) : AnalyticAt ℝ (trace f) 0 :=
  (show AnalyticAt ℝ f (incl 0) by simpa using ha).comp (incl.analyticAt 0)

theorem traceD {f : Z → ℝ} (ha : AnalyticAt ℝ f 0) :
    fderiv ℝ (trace f) 0 = (fderiv ℝ f 0).comp incl := by
  change fderiv ℝ (f ∘ incl) 0 = _
  rw [fderiv_comp 0 (show DifferentiableAt ℝ f (incl 0) by simpa using ha.differentiableAt)
    incl.differentiableAt,incl.fderiv,map_zero]

theorem traceDir {f : Z → ℝ} (ha : AnalyticAt ℝ f 0) (i : Fin 2) :
    dir (axis i) (trace f) 0 = dir (sp i) f 0 :=
  congrArg (fun L : D →L[ℝ] ℝ => L (axis i)) (traceD ha)

theorem gammaA (g : Ambient) (h : Normalized g) (i j : Fin 2) : AnalyticAt ℝ (g.gamma i j) 0 :=
  (((dirA (h.mixedA j) (sp i)).add (dirA (h.mixedA i) (sp j))).sub
    (dirA (h.tangentA i j) t)).div analyticAt_const (by norm_num)

private theorem on_axes (A C : D →L[ℝ] ℝ) (h₀ : A dx = C dx) (h₁ : A dt = C dt) : A = C := by
  apply ContinuousLinearMap.ext
  intro z
  have e : z.1 • dx + z.2 • dt = z := by ext <;> simp [dx,dt]
  calc
    A z = A (z.1 • dx + z.2 • dt) := congrArg A e.symm
    _ = C (z.1 • dx + z.2 • dt) := by rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,h₀,h₁]
    _ = C z := congrArg C e

/-- From a normalized three-dimensional metric in the adapted cubic chart
and its Gauss-compatible centre data to the whole initial surface and its
transverse speed. No initial embedding or analytic velocity is assumed. -/
theorem prepared {m : ℕ} (ck : FirstOrder (State (Vec (m+2)))) (g : Ambient)
    (B K L P Q : Vec m) (rank : Function.Injective (normals B K L).mulVec)
    (h : Adapted g B K L P Q) :
    Prepared g.slice g.data (trace g.transverse) B K L P Q := by
  have n := h.normal
  have zero {f : Z → ℝ} (a : AnalyticAt ℝ f 0) (d : fderiv ℝ f 0 = 0) : fderiv ℝ (trace f) 0 = 0 := by
    rw [traceD a,d]; simp
  have ga (i j : Fin 2) := gammaA g n i j
  have gz (i j : Fin 2) : g.gamma i j 0 = 0 := by
    simp [Ambient.gamma,LongShear.gamma,dir,n.mixedD,n.tangentD]
  have gammaD (j : Fin 3) : HasFDerivAt (trace (g.gamma (pair j).1 (pair j).2))
      (lin ((![B,K,L] j) ⬝ᵥ P) ((![B,K,L] j) ⬝ᵥ Q)) 0 := by
    have a := ga (pair j).1 (pair j).2
    have f₀ := (traceDir a 0).trans (h.mixedJet j 0)
    have f₁ := (traceDir a 1).trans (h.mixedJet j 1)
    have d : fderiv ℝ (trace (g.gamma (pair j).1 (pair j).2)) 0 =
        lin ((![B,K,L] j) ⬝ᵥ P) ((![B,K,L] j) ⬝ᵥ Q) := by
      apply on_axes
      · simpa [dir,axis,lin,dx] using f₀
      · simpa [dir,axis,lin,dt] using f₁
    exact d ▸ (traceA a).differentiableAt.hasFDerivAt
  apply prepare_from_metric ck g.slice g.data (trace g.transverse) B K L P Q rank
  · exact ⟨traceA (n.tangentA 0 0),traceA (n.tangentA 0 1),traceA (n.tangentA 1 1)⟩
  · exact (n.tangent0 0 0).trans (if_pos rfl)
  · exact (n.tangent0 0 1).trans (if_neg (by decide))
  · exact (n.tangent0 1 1).trans (if_pos rfl)
  · exact zero (n.tangentA 0 0) (n.tangentD 0 0)
  · exact zero (n.tangentA 0 1) (n.tangentD 0 1)
  · exact zero (n.tangentA 1 1) (n.tangentD 1 1)
  · exact h.tangentialGauss
  · apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j
    · exact traceA (n.mixedA 0)
    · exact traceA (n.mixedA 1)
    · exact traceA (ga 0 0)
    · exact traceA (ga 0 1)
    · exact traceA (ga 1 1)
  · funext j
    fin_cases j <;> simp [Ambient.data,trace,n.mixed0,gz]
  · intro j
    have dm (i : Fin 2) : HasFDerivAt (trace (g.mixed i)) (0 : D →L[ℝ] ℝ) 0 :=
      zero (n.mixedA i) (n.mixedD i) ▸ (traceA (n.mixedA i)).differentiableAt.hasFDerivAt
    fin_cases j
    · exact dm 0
    · exact dm 1
    · exact gammaD 0
    · exact gammaD 1
    · exact gammaD 2
  · exact traceA n.transverseA
  · exact n.transverse0
  · exact zero n.transverseA n.transverseD

end
end Conformal49.LongThreeMetric
