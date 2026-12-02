import Schlafli.DifferentiatedGalerkinMixedActual
import Schlafli.DifferentiatedGalerkinSobolevPoint
import Schlafli.DifferentiatedGalerkinSlabNorm

namespace Schlafli.DifferentiatedGalerkinStageSlope
open Set Filter PhysicalGalerkin TorusEvolutionEnergy DifferentiatedGalerkinTame DifferentiatedGalerkinClosed
open DifferentiatedGalerkinData DifferentiatedGalerkinSharpBounds DifferentiatedGalerkinSobolev
open DifferentiatedGalerkinTimeIntegral DifferentiatedGalerkinSlabNorm DifferentiatedGalerkinSobolevPoint
open SpatialJetCalculus SpatialJetSmooth SpatialJetGradient DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinMixedEquation
open DifferentiatedGalerkinMixedWords SmoothGalerkinLimit SmoothGalerkinLimitPDE
open scoped Topology ContDiff
noncomputable section

/-- Gronwall's multiplying constant is independent of the cutoff T and of the
amplitude h. The H³ forcing contributes its low amplitude exactly once. -/
theorem high_uniform {a b c M G H low E₃ L : ℝ} (d : ℕ) (hM : 0≤M) (hL : 0≤L)
    (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y) :
    ∃ C : ℝ, 0≤C ∧ ∀ T h t : ℝ, 1≤T → 0≤h → t∈Icc a b →
      integralBound a b c M G H low E₃ (L*h^2) d
        (fun _ => X*(T^(d+1))^2) (fun _ => Y*(T^(d+1))^2*h^2) t ≤ C*(T^(d+1)*h)^2 := by
  let K := (G+H+M+M*(2*scale d*low))/c
  let C := (Real.exp (|K| *(b-a))*(M*2))*
    ((scale d*matrixFactor*thirdCeiling a b c M G H low E₃ 1)*L*((b-a)*X)+(b-a)*Y)
  refine ⟨max C 0, le_max_right _ _,fun T h t ht hh ti => ?_⟩
  have tn := zero_le_one.trans ht
  have z := integral_le (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃) d hM
    (mul_nonneg hL (sq_nonneg h)) (fun _ => X*(T^(d+1))^2) (fun _ => Y*(T^(d+1))^2*h^2)
    continuousOn_const continuousOn_const (fun _ _ => by positivity) (fun _ _ => by positivity) t ti
  apply z.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg (T^(d+1)*h)))
  dsimp [C,K]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring_nf
  exact le_rfl

/-- The pointwise spatial solution input to the time-recovery induction follows
from the actual energy estimate. The sole fixed cost is two spatial derivatives. -/
theorem spatial_stages {I : Type*} {a b c M G H low E₃ L : ℝ} (ab : a≤b)
    (hc : 0<c) (hM : 0≤M) (hL : 0≤L) (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (U : I → Comps → Family a b) (towers : ∀ n i, Tower (U n i))
    (X Y : ℕ → ℝ) (hX : ∀ q,0≤X q) (hY : ∀ q,0≤Y q)
    (estimate : ∀ n d i t, t∈Icc a b →
      Summable (smass (d+1) (slice ab (U n i []) t)) ∧
      c*normSq (d+1) (slice ab (U n i []) t) ≤ integralBound a b c M G H low E₃ (L*(h n)^2) d
        (fun _ => X (d+1)*((T n)^(d+1))^2) (fun _ => Y (d+1)*((T n)^(d+1))^2*(h n)^2) t)
    (i : Comps) (s : Word) : Bound T (fun n => (T n)^2*h n) a b s.length (fun n x => axis ab x (U n i s)) := by
  let m := s.length+2
  obtain ⟨C,cn,ctrl⟩ := high_uniform (a:=a) (b:=b) (c:=c) (G:=G) (H:=H) (low:=low) (E₃:=E₃)
    (s.length+1) hM hL (X m) (Y m) (hX _) (hY _)
  have rad : 0≤DifferentiatedGalerkinData.radius := tsum_nonneg fun k => FourierSchur.latticeWeight_nonneg _ (pair k)
  let R := Real.sqrt (DifferentiatedGalerkinData.radius*C/c)
  have rp : 0≤R := Real.sqrt_nonneg _
  refine ⟨(2*Real.pi)^s.length*R,mul_nonneg (by positivity) rp,fun n x t hti => ?_⟩
  have ti : t∈Icc a b := ⟨hti.1.le,hti.2.le⟩
  obtain ⟨sm,est⟩ := estimate n (s.length+1) i t ti
  let g := slice ab (U n i []) t
  have cv : c*normSq m g≤C*((T n)^m*h n)^2 := est.trans (ctrl _ _ _ (ht _) (hh _) ti)
  have tn := zero_le_one.trans (ht n)
  have nn : 0≤normSq m g := tsum_nonneg fun _ => sq_nonneg _
  have high : Real.sqrt (DifferentiatedGalerkinData.radius*normSq m g) ≤ R*((T n)^m*h n) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg rp (mul_nonneg (pow_nonneg tn _) (hh n)))).mp
    rw [Real.sq_sqrt (mul_nonneg rad nn),mul_pow,show R^2=_ from Real.sq_sqrt (div_nonneg (mul_nonneg rad cn) hc.le)]
    calc
      _ ≤ DifferentiatedGalerkinData.radius*(C*((T n)^m*h n)^2/c) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr ((mul_comm _ _).trans_le cv)) rad
      _ = _ := by ring
  have pt := pointwise ab (U n i) (towers n i) s t ti (dx x) sm
  exact pt.trans ((mul_le_mul_of_nonneg_left high (by positivity : 0≤(2*Real.pi)^s.length)).trans_eq
    (by change _ = ((2*Real.pi)^s.length*R)*(T n)^s.length*((T n)^2*h n); dsimp [m];rw [pow_add];ring))

#print axioms spatial_stages
end
end Schlafli.DifferentiatedGalerkinStageSlope
