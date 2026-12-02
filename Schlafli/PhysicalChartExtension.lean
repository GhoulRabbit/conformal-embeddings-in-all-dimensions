import Schlafli.PeriodicGeometricExtension

namespace Schlafli.PhysicalChartExtension
open Set ParameterVariation GlobalPeriodicInput GlobalPeriodicBounds PhysicalBallInverse PeriodicGeometricExtension
open PhysicalGalerkin RealCauchyRightInverse TorusCauchyRightInverse ThreeMovingPencil MovingEvolution
open scoped Topology ContDiff
noncomputable section

/-- Pull a physical function through the common bounded chart. Smoothness is
needed only on a neighborhood of its range. -/
def sample {R : ℝ} (large : 1/3<R) (F : T→ℝ) (h : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) : Datum where
  val := fun p => (F (PeriodicBallChart.physical p):ℂ)
  smooth := by
    apply Complex.ofRealCLM.contDiff.comp
    apply contDiff_iff_contDiffAt.mpr; intro p
    have b := (PeriodicBallChart.global_physical_bound (chart p)).trans_lt large
    have hx : PeriodicBallChart.physical (chart p) ∈ Metric.ball (0:T) R := by simpa [Metric.mem_ball] using b
    exact (h.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).comp p PeriodicBallChart.physical_smooth.contDiffAt

def physicalExtension {s R : ℝ} (large : 1/3<R) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
    (h : Regular s R u v w e) : Extension where
  principal d i j := sample large _ (h.principal d i j)
  lower i j := sample large _ (h.lower i j)
  forcing i := sample large _ (h.forcing i)

theorem physical_matches {s r R : ℝ} (large : 1/3<R) (small : r≤1/100)
    (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (h : Regular s R u v w e) :
    Matches (physicalExtension large u v w e h) s r u v w e := by
  have agree (F : T→ℝ) (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) (x : T) (hx : x∈Metric.ball 0 r) :
      SmoothGalerkinLimitPDE.slice (by norm_num) (slab (sample large F hF) 0 1)
        (observation x+TorusCauchyRightInverse.center).1
          (point (observation x+TorusCauchyRightInverse.center).2.1 (observation x+TorusCauchyRightInverse.center).2.2)
        =(F x:ℂ) := by
    have q := (centered_ball (small.trans (by norm_num : (1:ℝ)/100≤1/6)) hx).1
    rw [PeriodicLocalExtension.slab_read _ _ ⟨q.1.le,q.2.le⟩]
    change (F (PeriodicBallChart.physical (chart (observation x+TorusCauchyRightInverse.center))):ℂ)=_
    rw [PeriodicBallChart.on_ball small x hx]
  exact ⟨fun x hx i j => (agree _ (h.principal 0 i j) x hx).trans (by simp [PeriodicGeometricExtension.principal]),
    fun x hx i j => (agree _ (h.principal 1 i j) x hx).trans (by simp [PeriodicGeometricExtension.principal]),
    fun x hx i j => agree _ (h.lower i j) x hx,fun x hx i => agree _ (h.forcing i) x hx⟩

def physicalProduct (t : ℝ) (x : PrincipalBridge.Torus) : T :=
  PeriodicBallChart.physical (t,PhysicalCoefficientBridge.spaceEquiv.symm x)

def actualPrincipal (s : ℝ) (u : T→T) (v : T→N) (t : ℝ) (d : Fin 2) (p : PrincipalBridge.Torus) :
    ThreePolynomialEnergy.Mat :=
  GramPhysicalPerturbation.referenceMatrices (MovingMetricIdentity.actualJet s u v (physicalProduct t p)) d

def actualLower (s : ℝ) (u : T→T) (v : T→N) (t : ℝ) (p : PrincipalBridge.Torus) : ThreePolynomialEnergy.Mat :=
  zeroth (MovingMetricIdentity.actualJet s u v (physicalProduct t p))

theorem principal_read {s R : ℝ} (large : 1/3<R) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
    (h : Regular s R u v w e) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (d : Fin 2)
    (cont : ∀ i l, Continuous (fun p => actualPrincipal s u v t d p i l)) :
    DifferentiatedGalerkinLimit.first (by norm_num) (A (physicalExtension large u v w e h)) t d =
      GeometricFourierControl.realBlock (actualPrincipal s u v t d) cont := by
  funext i l; ext x
  change ((PeriodicGeometricExtension.principal s u v d i l
    (PeriodicBallChart.physical ((projIcc 0 1 (by norm_num) t).val,x)):ℝ):ℂ)=_
  rw [projIcc_of_mem (by norm_num) ht]
  change ((PeriodicGeometricExtension.principal s u v d i l (PeriodicBallChart.physical (t,x)):ℝ):ℂ)=
    (actualPrincipal s u v t d (PhysicalCoefficientBridge.spaceEquiv x) i l:ℂ)
  unfold actualPrincipal physicalProduct
  rw [PhysicalCoefficientBridge.spaceEquiv.symm_apply_apply]
  fin_cases d <;> rfl

theorem lower_read {s R : ℝ} (large : 1/3<R) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
    (h : Regular s R u v w e) (t : ℝ) (ht : t∈Icc (0:ℝ) 1)
    (cont : ∀ i l, Continuous (fun p => actualLower s u v t p i l)) :
    DifferentiatedGalerkinLimit.lower (by norm_num) (B (physicalExtension large u v w e h)) t =
      GeometricFourierControl.realBlock (actualLower s u v t) cont := by
  funext i l; ext x
  change ((PeriodicGeometricExtension.lower s u v i l
    (PeriodicBallChart.physical ((projIcc 0 1 (by norm_num) t).val,x)):ℝ):ℂ)=_
  rw [projIcc_of_mem (by norm_num) ht]
  change ((PeriodicGeometricExtension.lower s u v i l (PeriodicBallChart.physical (t,x)):ℝ):ℂ)=
    (PeriodicGeometricExtension.lower s u v i l
      (PeriodicBallChart.physical (t,PhysicalCoefficientBridge.spaceEquiv.symm (PhysicalCoefficientBridge.spaceEquiv x))):ℂ)
  rw [PhysicalCoefficientBridge.spaceEquiv.symm_apply_apply]

#print axioms principal_read
#print axioms lower_read
#print axioms physical_matches
end
end Schlafli.PhysicalChartExtension