import Schlafli.FourierLowerGuard
import Schlafli.NewtonGuardedComposition

namespace Schlafli.NewtonStageCoefficientGrowth
open NewtonGuardedComposition NewtonPhysicalBounds NewtonTorusSmoothing NewtonFourierTail
open ConcreteNewtonStage FourierRawJetBounds FourierSeedTube MovingMetricIdentity ThreeMovingPencil
open ThreeParameterMap ThreePolynomialSeed GramPhysicalPerturbation
open scoped ContDiff Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1400000
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time

local instance matProper : ProperSpace ThreePolynomialEnergy.Mat :=
  inferInstanceAs (ProperSpace (Fin 3 → Fin 3 → ℝ))
local instance jetProper : ProperSpace Jet := by unfold Jet; infer_instance
abbrev Bundle := Jet × ℝ
def base (x : FourierSeedTube.P) : Bundle := (rawSeed x,quad ThreeReferenceData.schouten x)
def input : Set FourierSeedTube.P := Metric.closedBall 0 1
def domain : Set Bundle := (Prod.fst ⁻¹' Ω) ∩ {q | 0 < 1+q.1.1*q.2}
theorem base_smooth : ContDiff ℝ ∞ base := by
  apply seed_smooth.prodMk
  unfold quad ThreePolynomialSeed.dot act
  repeat' first | exact contDiff_const | exact contDiff_apply ℝ ℝ _ | apply ContDiff.mul | apply ContDiff.add

theorem domain_open : IsOpen domain := (isOpen_interior.preimage continuous_fst).inter
  (isOpen_lt continuous_const (continuous_const.add (continuous_fst.fst.mul continuous_snd)))
theorem base_inside (x : FourierSeedTube.P) : base x∈domain := ⟨seed_inside x,by change 0<1+(0:ℝ)*_; simp⟩

abbrev FieldFamily (m : ℕ) := ℕ → Fin m → Field
def reading (θ : ℕ→ℝ) {m : ℕ} (v : FieldFamily m) (n : ℕ) (x : FourierSeedTube.P) (i : Fin m) :=
  (ambient θ (fun l => v l i) (n+1) (descend x)).re

def cost (j : ℕ) : ℝ := max 1 ((max 1 ‖omega‖)^(j+2)*NewtonPointwise.embeddingConstant)
private theorem cost_one (j : ℕ) : 1≤cost j := le_max_left _ _
def Guard (θ : ℕ→ℝ) {m : ℕ} (v : FieldFamily m) (M : ℝ) (n : ℕ) :=
  ∀ i, normAt 10 (ambient θ (fun l => v l i) (n+1))≤M

theorem reading_bound {θ : ℕ→ℝ} (mono : Monotone θ) (ht : ∀ n,1≤θ n) {m : ℕ} (v : FieldFamily m)
    {M : ℝ} (hm : 0≤M) {n : ℕ} (h : Guard θ v M n) (j : ℕ) (i : Fin m) :
    Bound (j+2) (cost j*M*(θ n)^j) (fun x => reading θ v n x i) := by
  refine ⟨?_,?_⟩
  · change ContDiff ℝ ∞ (fun x => (ambient θ (fun l => v l i) (n+1) (descend x)).re)
    rw [ambient_reproject mono _ n]; exact Complex.reCLM.contDiff.comp (lift_smooth _ _)
  · intro k hk x
    have z := NewtonBackgroundGuard.real_bounded k 7 (θ n) (ht n) (ambient θ (fun l => v l i) (n+1)) x
    rw [banded_fixed (ambient_banded mono (fun l => v l i) n)] at z
    change ‖iteratedFDeriv ℝ k (fun y => (ambient θ (fun l => v l i) (n+1) (descend y)).re) x‖ ≤ _
    rw [ambient_reproject mono _ n]
    have p₁ : ‖omega‖^k≤(max 1 ‖omega‖)^(j+2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hk)
    have p₂ : (θ n)^(k-7)≤(θ n)^j := pow_le_pow_right₀ (ht n) (by omega)
    have ep := Real.sqrt_nonneg (∑' k : NewtonFourierTail.Mode,(1/(weight k)^3)^2)
    calc
      _ ≤ _ := z.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i) (Real.sqrt_nonneg _))
        (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (ht n)) _)))
      _ = (‖omega‖^k*NewtonPointwise.embeddingConstant)*M*(θ n)^(k-7) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right p₁ ep).trans (le_max_right _ _)) hm) p₂
        (pow_nonneg (zero_le_one.trans (ht n)) _) (mul_nonneg (zero_le_one.trans (cost_one j)) hm)

def delta (θ : ℕ→ℝ) (s : ℝ) (u : FieldFamily 3) (v : FieldFamily 2) (w : FieldFamily 1) (n : ℕ) (p : FourierSeedTube.P) : Bundle :=
  (actualJet s (reading θ u n) (reading θ v n) p,reading θ w n p 0)

theorem delta_bound {θ : ℕ→ℝ} (mono : Monotone θ) (ht : ∀ n,1≤θ n) {M s : ℝ} (hm : 0≤M) (hs : |s|≤M)
    (u : FieldFamily 3) (v : FieldFamily 2) (w : FieldFamily 1)
    {n : ℕ} (hu : Guard θ u M n) (hv : Guard θ v M n) (hw : Guard θ w M n) (j : ℕ) :
    Bound j (cost j*M*(θ n)^j) (delta θ s u v w n) := by
  have p : 1 ≤ (θ n)^j := one_le_pow₀ (ht n)
  have cm : M ≤ cost j*M := le_mul_of_one_le_left hm (cost_one j)
  have sbd : |s|≤cost j*M*(θ n)^j := hs.trans (cm.trans (le_mul_of_one_le_right (hm.trans cm) p))
  have hc := (abs_nonneg s).trans sbd
  exact assemble_prod hc (actual_bound j hc sbd _ _ (reading_bound mono ht u hm hu j)
    (reading_bound mono ht v hm hv j)) ((reading_bound mono ht w hm hw j 0).weaken (by omega))

def stage (θ : ℕ→ℝ) (s : ℝ) (u : FieldFamily 3) (v : FieldFamily 2) (w : FieldFamily 1) (n : ℕ) (x : FourierSeedTube.P) : Bundle :=
  (actualJet s (cubic+reading θ u n) (seedNormal+reading θ v n) x,quad ThreeReferenceData.schouten x+reading θ w n x 0)

theorem stage_eq {θ : ℕ→ℝ} (mono : Monotone θ) (ht : ∀ n,1≤θ n) {M : ℝ} (hm : 0≤M) (s : ℝ)
    (u : FieldFamily 3) (v : FieldFamily 2) (w : FieldFamily 1)
    {n : ℕ} (hu : Guard θ u M n) (hv : Guard θ v M n) :
    stage θ s u v w n=base+delta θ s u v w n := by
  have smooth {m : ℕ} (v : FieldFamily m) (h : Guard θ v M n) : ContDiff ℝ ∞ (reading θ v n) :=
    contDiff_pi.mpr fun i => (reading_bound mono ht v hm h 0 i).smooth
  funext x
  exact Prod.ext (actual_add s _ _ _ _ cubic_smooth (smooth _ hu) normal_smooth (smooth _ hv) x) rfl

/-- One admissible Newton stage. The H10 guard tests only its actual
accumulated lower Fourier modes; nothing is assumed about future stages. -/
structure Sample (η : ℝ) where
  θ : ℕ → ℝ
  mono : Monotone θ
  ht : ∀ n, 1≤θ n
  s : ℝ
  hs : |s|≤η
  u : FieldFamily 3
  v : FieldFamily 2
  w : FieldFamily 1
  n : ℕ
  hu : Guard θ u η n
  hv : Guard θ v η n
  hw : Guard θ w η n

def Sample.Z {η : ℝ} (i : Sample η) := stage i.θ i.s i.u i.v i.w i.n
def Sample.scale {η : ℝ} (i : Sample η) := i.θ i.n

/-- The tube, tolerance and all derivative constants precede the entire
class of records, including the varying cutoffs, orbits and prefix lengths. -/
theorem uniform_raw :
    ∃ η : ℝ, 0<η ∧ ∃ K : Set Bundle, IsCompact K ∧ K⊆domain ∧
      (∀ i : Sample η,ContDiff ℝ ∞ i.Z) ∧ (∀ (i : Sample η) x, x∈input → i.Z x∈K) ∧
      ∀ j : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (i : Sample η) x, x∈input →
        ‖iteratedFDeriv ℝ j i.Z x‖≤C*i.scale^j := by
  let B := base '' input
  have compact : IsCompact input := isCompact_closedBall _ _
  have hB : IsCompact B := compact.image base_smooth.continuous
  obtain ⟨r,hr,sub⟩ := hB.exists_cthickening_subset_open domain_open (fun _ ⟨p,_,e⟩ => e ▸ base_inside p)
  let η := r/(cost 0)
  have hcost : 0 < cost 0 := zero_lt_one.trans_le (cost_one 0)
  have hη : 0<η := div_pos hr hcost
  have eq : cost 0*η=r := by dsimp [η]; field_simp
  have d (i : Sample η) := delta_bound i.mono i.ht hη.le i.hs i.u i.v i.w i.hu i.hv i.hw
  have e (i : Sample η) : i.Z=base+delta i.θ i.s i.u i.v i.w i.n :=
    stage_eq i.mono i.ht hη.le i.s i.u i.v i.w i.hu i.hv
  refine ⟨η,hη,Metric.cthickening r B,hB.cthickening,sub,fun i => e i ▸ base_smooth.add (d i 0).smooth,?_,?_⟩
  · intro i x hx
    apply Metric.mem_cthickening_of_dist_le (i.Z x) (base x) r B ⟨x,hx,rfl⟩
    rw [e,dist_eq_norm,Pi.add_apply,add_sub_cancel_left]
    simpa [eq] using (d i 0).size 0 le_rfl x
  · intro j
    obtain ⟨A,hA⟩ := compact.exists_bound_of_continuousOn
      (base_smooth.continuous_iteratedFDeriv (m:=j) (finite_le j)).continuousOn
    let C := max 0 A+cost j*η
    have cA := le_max_right 0 A
    have hC : 0≤C := add_nonneg (le_max_left _ _) (mul_nonneg (zero_le_one.trans (cost_one j)) hη.le)
    refine ⟨C,hC,?_⟩
    intro i x hx
    rw [e,iteratedFDeriv_add_apply (base_smooth.of_le (finite_le j)).contDiffAt
      ((d i j).smooth.of_le (finite_le j)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    dsimp [C]
    rw [add_mul]
    exact add_le_add ((hA x hx).trans (cA.trans (le_mul_of_one_le_right (le_max_left _ _) (one_le_pow₀ (i.ht i.n)))))
      ((d i j).size j le_rfl x)

#print axioms uniform_raw
end
end Schlafli.NewtonStageCoefficientGrowth
