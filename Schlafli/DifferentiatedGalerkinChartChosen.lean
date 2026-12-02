import Schlafli.DifferentiatedGalerkinChartPullback
import Schlafli.SeedBallTrace

namespace Schlafli.DifferentiatedGalerkinChartChosen
open Set ParameterVariation PhysicalGalerkin GlobalPeriodicBounds CauchyToMetric MovingEvolution
open PeriodicGeometricExtension PhysicalChartExtension DifferentiatedGalerkinChartPullback
open DifferentiatedGalerkinOrdinaryChosen DifferentiatedGalerkinMixedWords
open DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinMixedEquation SpatialJetCalculus SpatialJetGradient
open SmoothGalerkinLimit SmoothGalerkinLimitJets
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000

def physicalUpper (F : T→ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ p∈Metric.closedBall (0:T) (1/3), ‖iteratedFDeriv ℝ m F p‖≤C

def matrix (s : ℝ) (u : T→T) (v : T→N) : Entry → T → ℝ
  | .first d i l => PeriodicGeometricExtension.principal s u v d i l
  | .lower i l => PeriodicGeometricExtension.lower s u v i l

private theorem matReg {s R : ℝ} {u : T→T} {v : T→N} {w : T→ℝ} {e : T→J3}
    (r : Regular s R u v w e) (v₀ : Entry) : ContDiffOn ℝ ∞ (matrix s u v v₀) (Metric.ball 0 R) := by
  cases v₀ with
  | first d i l => exact r.principal d i l
  | lower i l => exact r.lower i l

private theorem matRead {s R : ℝ} (large : 1/3<R) (u : T→T) (v : T→N) (w : T→ℝ) (e : T→J3)
    (r : Regular s R u v w e) (v₀ : Entry) :
    entry (physicalExtension large u v w e r).principal (physicalExtension large u v w e r).lower v₀ =
      sample large (matrix s u v v₀) (matReg r v₀) := by cases v₀ <;> rfl

/-- Apply the finite-order tame estimate to the actual Fourier trace selected by the
geometric right inverse. All tests on the inputs are ordinary Euclidean derivative
bounds on the fixed physical ball. The chosen trace is independent of these tests. -/
theorem given_solution {I : Type*} (T₀ h : I → ℝ) (ht : ∀ n,1≤T₀ n) (hh : ∀ n,0≤h n)
    {M G H : ℝ} (hm : 0≤M)
    (s : I→ℝ) (u : I→T→T) (v : I→T→N) (w : I→T→ℝ) (e : I→T→J3)
    (sol : ∀ n, SeedBallTrace.Solution M G H (s n) (u n) (v n) (w n) (e n))
    (J : ℕ) (K L : ℝ) (kn : 0≤K) (ln : 0≤L) (X Y : ℕ → ℝ) (xn : ∀ m,0≤X m) (yn : ∀ m,0≤Y m)
    (fixed : ∀ n z m, m≤4 → physicalUpper (matrix (s n) (u n) (v n) z) m K)
    (forceLow : ∀ n i m, m≤3 → physicalUpper (forcing (s n) (u n) (v n) (w n) (e n) i) m (L*h n))
    (coeff : ∀ n z m, m≤J+2 → physicalUpper (matrix (s n) (u n) (v n) z) m (X m*(T₀ n)^m))
    (force : ∀ n i m, m≤J+2 → physicalUpper (forcing (s n) (u n) (v n) (w n) (e n) i) m (Y m*(T₀ n)^m*h n)) :
    ∀ q i (z : Word), q+z.length≤J → Bound T₀ (fun n => (T₀ n)^2*h n) 0 1 (q+z.length)
      (fun n x => jet (by norm_num : (0:ℝ)≤1) x q (jets (fun k => (sol n).ζ (i,k)) z)) := by
  let E := fun n => physicalExtension (by norm_num : (1:ℝ)/3<1/2) (u n) (v n) (w n) (e n) (sol n).regular
  choose D dn bd using fun m => sample_bound m
  choose U un ub using fun m => weighted m X xn
  choose V vn vb using fun m => weighted m Y yn
  let D₀ := ∑ j∈Finset.range 5, D j
  have nn : 0≤D₀ := Finset.sum_nonneg fun j _ => dn j
  have major {m : ℕ} (h : m≤4) : D m≤D₀ :=
    Finset.single_le_sum (f:=D) (fun j _ => dn j) (Finset.mem_range.mpr (by omega))
  apply DifferentiatedGalerkinOrdinaryChosen.given_z (by norm_num : (0:ℝ)<1) T₀ h ht hh
    (fun n => (E n).principal) (fun n => (E n).lower) (fun n => (E n).forcing)
    (by norm_num : 0<(81:ℝ)/1600) hm (fun n => (sol n).ζ) (fun n => (sol n).cert) J (D₀*K) (D₀*L)
    (mul_nonneg nn kn) (mul_nonneg nn ln) U V un vn
  · intro n z m mj
    dsimp only [E]; rw [matRead]; intro x t _
    exact (bd m (by norm_num : (1:ℝ)/3<1/2) _ (matReg (sol n).regular z) kn
      (fun j jm => fixed n z j (jm.trans mj)) (t,x)).trans (mul_le_mul_of_nonneg_right (major mj) kn)
  · intro n i m mj x t _
    have amp := mul_nonneg ln (hh n)
    exact (bd m (by norm_num : (1:ℝ)/3<1/2) _ ((sol n).regular.forcing i) amp
      (fun j jm => forceLow n i j (jm.trans mj)) (t,x)).trans
      ((mul_le_mul_of_nonneg_right (major (by omega : m≤4)) amp).trans_eq (by ring))
  · intro n z m mj
    dsimp only [E]; rw [matRead]
    simpa only [mul_one] using ub m (by norm_num : (1:ℝ)/3<1/2) _ (matReg (sol n).regular z) (T₀ n) 1
      (ht n) zero_le_one (fun j jm => by simpa only [mul_one] using coeff n z j (jm.trans mj)) 0 1
  · intro n i m mj
    exact vb m (by norm_num : (1:ℝ)/3<1/2) _ ((sol n).regular.forcing i) (T₀ n) (h n) (ht n) (hh n)
      (fun j jm => force n i j (jm.trans mj)) 0 1

#print axioms given_solution
end
end Schlafli.DifferentiatedGalerkinChartChosen
