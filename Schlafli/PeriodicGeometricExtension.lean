import Schlafli.PeriodicLocalExtension

namespace Schlafli.PeriodicGeometricExtension
open Set PhysicalGalerkin ThreeMovingPencil MovingEvolution MovingMetricIdentity ParameterVariation
open CauchyToMetric RealCauchyRightInverse TorusCauchyRightInverse PhysicalBallInverse GlobalPeriodicBounds
open PeriodicLocalExtension
open scoped Topology ContDiff
noncomputable section

def principal (s : ℝ) (u : T→T) (v : T→N) (d : Fin 2) (i j : Comps) (x : T) : ℝ :=
  if d=0 then normalized (actualJet s u v x) (1,0) i j else normalized (actualJet s u v x) (0,1) i j

def lower (s : ℝ) (u : T→T) (v : T→N) (i j : Comps) (x : T) : ℝ :=
  zeroth (actualJet s u v x) i j

def forcing (s : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (i : Comps) (x : T) : ℝ :=
  source (actualJet s u v x) (PhysicalRightInverse.datum s w e x) i

structure Regular (s R : ℝ) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) : Prop where
  principal : ∀ d i j, ContDiffOn ℝ ∞ (PeriodicGeometricExtension.principal s u v d i j) (Metric.ball 0 R)
  lower : ∀ i j, ContDiffOn ℝ ∞ (PeriodicGeometricExtension.lower s u v i j) (Metric.ball 0 R)
  forcing : ∀ i, ContDiffOn ℝ ∞ (PeriodicGeometricExtension.forcing s u v w e i) (Metric.ball 0 R)

/-- Canonical extension of the original principal, lower and source terms onto
a single unit cylinder. The chosen constant principal matrices are restored
off the support of the physical cutoff. -/
def localExtension {s r R : ℝ} (hr : 0<r) (hR : r<R) (z : Jet)
    (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (h : Regular s R u v w e) : Extension where
  principal d i j := datum hr hR (if d=0 then normalized z (1,0) i j else normalized z (0,1) i j) _ (h.principal d i j)
  lower i j := datum hr hR (zeroth z i j) _ (h.lower i j)
  forcing i := datum hr hR 0 _ (h.forcing i)

/-- All three principal/lower/forcing comparisons needed in the ball right inverse
are theorems about its original geometric data. -/
theorem local_matches {s r R : ℝ} (hr : 0<r) (hR : r<R) (hsmall : r≤1/100) (z : Jet)
    (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3) (h : Regular s R u v w e) :
    Matches (localExtension hr hR z u v w e h) s r u v w e := by
  have agree (ref : ℝ) (F : T→ℝ) (hF : ContDiffOn ℝ ∞ F (Metric.ball 0 R)) (x : T) (hx : x∈Metric.ball 0 r) :
      SmoothGalerkinLimitPDE.slice (by norm_num) (slab (datum hr hR ref F hF) 0 1)
        (observation x+TorusCauchyRightInverse.center).1
          (point (observation x+TorusCauchyRightInverse.center).2.1 (observation x+TorusCauchyRightInverse.center).2.2)
        =(F x:ℂ) := by
    have q := (centered_ball (hsmall.trans (by norm_num : (1:ℝ)/100≤1/6)) hx).1
    exact (slab_read _ _ ⟨q.1.le,q.2.le⟩).trans (datum_agrees hr hR hsmall ref F hF x hx)
  exact ⟨fun x hx i j => (agree _ _ (h.principal 0 i j) x hx).trans (by simp [principal]),
    fun x hx i j => (agree _ _ (h.principal 1 i j) x hx).trans (by simp [principal]),
    fun x hx i j => agree _ _ (h.lower i j) x hx,fun x hx i => agree _ _ (h.forcing i) x hx⟩

#print axioms local_matches
end
end Schlafli.PeriodicGeometricExtension