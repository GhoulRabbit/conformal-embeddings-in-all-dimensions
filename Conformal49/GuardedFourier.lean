import Conformal49.GuardedNeighborhood
import Conformal49.PhysicalModeEstimates

/-! Two-scale Fourier summation on the actual atlas. The solution uses eight
source derivatives for absolute summation; the residual gains one derivative. -/
namespace Conformal49.GuardedFourier
open Set Filter Metric Matrix TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open SeriesOperator FiniteDepthSummation PhysicalJetBounds GuardedAtlas
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

def factor (A : ℝ) (n : ℕ) := A*2^n*latticeMass

theorem factor_nonneg {A : ℝ} (an : 0 ≤ A) (n : ℕ) : 0 ≤ factor A n :=
  mul_nonneg (mul_nonneg an (by positivity)) latticeMass_nonneg

private theorem weight {Q r B D c : ℝ} (q1 : 1 ≤ Q) (r1 : 1 ≤ r) (hc : 0 ≤ c)
    {s n : ℕ} (sn : s ≤ n) (low : c*r^8 ≤ B) (high : c*r^(n+8) ≤ D) :
    c*(Q+r)^s ≤ (2^n*(B*Q^n+D))*(1/r^8) := by
  have rp := zero_lt_one.trans_le r1
  have qp := zero_lt_one.trans_le q1
  have bn : 0 ≤ B := (mul_nonneg hc (pow_nonneg rp.le _)).trans low
  have dn : 0 ≤ D := (mul_nonneg hc (pow_nonneg rp.le _)).trans high
  rw [mul_one_div,le_div_iff₀ (pow_pos rp _)]
  have big := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) sn
  rcases le_total Q r with le | le
  · have z := pow_le_pow_left₀ (add_nonneg qp.le rp.le) (show Q+r ≤ 2*r by linarith) s
    rw [mul_pow] at z
    have mass : c*r^s*r^8 ≤ D := by
      rw [mul_assoc,←pow_add]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r1 (Nat.add_le_add_right sn _)) hc).trans high
    calc
      _ ≤ c*(2^s*r^s)*r^8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z hc) (pow_nonneg rp.le _)
      _ = 2^s*(c*r^s*r^8) := by ring
      _ ≤ 2^n*(B*Q^n+D) := mul_le_mul big (mass.trans (le_add_of_nonneg_left (mul_nonneg bn (pow_nonneg qp.le _))))
        (mul_nonneg (mul_nonneg hc (pow_nonneg rp.le _)) (pow_nonneg rp.le _)) (by positivity)
  · have z := pow_le_pow_left₀ (add_nonneg qp.le rp.le) (show Q+r ≤ 2*Q by linarith) s
    rw [mul_pow] at z
    have mass := mul_le_mul low (pow_le_pow_right₀ q1 sn) (pow_nonneg qp.le _) bn
    calc
      _ ≤ c*(2^s*Q^s)*r^8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z hc) (pow_nonneg rp.le _)
      _ = 2^s*((c*r^8)*Q^s) := by ring
      _ ≤ 2^n*(B*Q^n+D) := mul_le_mul big (mass.trans (le_add_of_nonneg_right dn))
        (mul_nonneg (mul_nonneg hc (pow_nonneg rp.le _)) (pow_nonneg qp.le _)) (by positivity)

variable {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (op : IsOpen Ω) (sg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)

include op sg piv

theorem solution {n : ℕ} {Q A : ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A) (w : PacketBounds a 8 n Q A)
    (v j : Fin 4) (f : TorusFourier.Field) (sf : ContDiff ℝ ord (f ∘ descend)) {B H : ℝ}
    (bn : 0 ≤ B) (hn : 0 ≤ H) (low : JetsOn univ (f ∘ descend) 8 B)
    (high : JetsOn univ (f ∘ descend) (n+8) H) :
    JetsOn (ball x₀ a.inner) (FiniteDepthInverse.solution a (unitVector v) f j) n (factor A n*(B*Q^n+H)) := by
  let W (k : Mode) := a.profileAt (unitVector v) 8 (angles k) (radius k) j
  let u (k : Mode) (x : E) := (tail f k*W k x).re
  have sw (k) : ContDiffOn ℝ ord (W k) (ball x₀ a.inner) := (a.smooth_pair op sg piv (unitVector v) 8 _ (radius_ge k) j).1
  have su (k) : ContDiffOn ℝ ord (u k) (ball x₀ a.inner) := (realWeight _).contDiff.comp_contDiffOn (sw k)
  have coefficient_bound (m : ℕ) (D : ℝ) (dn : 0 ≤ D) (jets : JetsOn univ (f ∘ descend) m D) (k) :
      ‖tail f k‖*radius k^m ≤ D := by
    have val := FiniteDepthFourier.coefficients f (sf.of_le (WithTop.coe_le_coe.mpr le_top)) dn
      (fun x => jets m le_rfl x (mem_univ x)) k
    exact (mul_le_mul_of_nonneg_right (tail_bound _ _) (pow_nonneg (radius_pos k).le _)).trans
      (val.trans (max_le (JetAlgebra.sup_of_periodic f.continuous dn jets) le_rfl))
  let K := A*(2^n*(B*Q^n+H))
  let M (_ : ℕ) (k : Mode) := K*(1/radius k^8)
  have sm (s : ℕ) : Summable (M s) := inverse_summable.mul_left _
  have cap (s : ℕ) (hs : s ≤ n) (k : Mode) (x) (hx : x ∈ ball x₀ a.inner) : ‖iteratedFDeriv ℝ s (u k) x‖ ≤ M s k := by
    have bd := weighted_jets ((sw k).contDiffAt (isOpen_ball.mem_nhds hx)) s (tail f k)
    have wave := (w s hs v j (angles k) (radius k) (radius_ge k) x hx).1
    have mass := weight q1 (radius_ge k) (norm_nonneg (tail f k)) hs (coefficient_bound 8 B bn low k)
      (coefficient_bound (n+8) H hn high k)
    apply (bd.trans (mul_le_mul_of_nonneg_left wave (norm_nonneg _))).trans
    calc
      _ = A*(‖tail f k‖*(Q+radius k)^s) := by ring
      _ ≤ A*((2^n*(B*Q^n+H))*(1/radius k^8)) := mul_le_mul_of_nonneg_left mass an
      _ = _ := by dsimp only [M,K]; ring
  intro s hs x hx
  apply (LocalSeriesFinite.jet_bound isOpen_ball (convex_ball _ _).isPreconnected su (fun j _ => sm j) cap hs hx).trans_eq
  change (∑' k : Mode, K*(1/radius k^8)) = _
  rw [tsum_mul_left]
  dsimp only [factor,K,latticeMass]
  ring

theorem error {n : ℕ} {Q A : ℝ} (q1 : 1 ≤ Q) (an : 0 ≤ A) (w : PacketBounds a 8 (n+1) Q A)
    (v j : Fin 4) (f : TorusFourier.Field) (sf : ContDiff ℝ ord (f ∘ descend)) {B H : ℝ}
    (bn : 0 ≤ B) (hn : 0 ≤ H) (low : ‖f‖ ≤ B) (high : JetsOn univ (f ∘ descend) n H) :
    JetsOn (ball x₀ a.inner) (FiniteAtlasResponse.error a (unitVector v) f j) (n+1)
      ((factor A (n+1)+1)*(B*Q^(n+1)+H)) := by
  let W (k : Mode) := a.defectAt (unitVector v) 8 (angles k) (radius k) j
  have sw (k) : ContDiffOn ℝ ord (W k) (ball x₀ a.inner) := (a.smooth_pair op sg piv (unitVector v) 8 _ (radius_ge k) j).2
  have freq (k : Mode) : ‖tail f k‖*radius k^n ≤ H := by
    have e := FiniteDepthFourier.coefficients f (sf.of_le (WithTop.coe_le_coe.mpr le_top)) hn (fun x => high n le_rfl x (mem_univ x)) k
    exact (mul_le_mul_of_nonneg_right (tail_bound _ _) (pow_nonneg (radius_pos _).le _)).trans
      (e.trans (max_le (JetAlgebra.sup_of_periodic f.continuous hn high) le_rfl))
  have uq := zero_le_one.trans q1
  have sm := FiniteDepthFourier.estimate isOpen_ball (convex_ball _ _).isPreconnected sw uq (A := fun _ => A) (fun _ => an)
    (fun s hs k x hx => (w s hs v j (angles k) (radius k) (radius_ge k) x hx).2)
    (fun k => (tail_bound f k).trans ((coeff_sup f k).trans low)) freq
  let z := (coeff f 0).re*unitVector v j
  have part : ‖(coeff f 0).re‖ ≤ B := (Complex.abs_re_le_norm _).trans ((coeff_sup f 0).trans low)
  have unit : ‖unitVector v j‖ ≤ 1 := by simp only [unitVector]; split <;> norm_num
  have constant : ‖z‖ ≤ B := by
    rw [show z = (coeff f 0).re*unitVector v j from rfl,norm_mul]
    exact (mul_le_mul part unit (norm_nonneg _) bn).trans_eq (mul_one _)
  have cj : JetsOn (ball x₀ a.inner) (fun _ : E => z) (n+1) B := by
    intro s _ x _
    cases s with
    | zero => simpa only [norm_iteratedFDeriv_zero] using constant
    | succ s => rw [iteratedFDeriv_succ_const]; simpa using bn
  have jseries : JetsOn (ball x₀ a.inner) (FiniteDepthFourier.series (tail f) W) (n+1) (factor A (n+1)*(B*Q^(n+1)+H)) := by
    intro s hs x hx
    apply (sm.2 s hs x hx).trans
    have growth : B*Q^s+H ≤ B*Q^(n+1)+H := add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1 hs) bn) _
    calc
      _ ≤ A*(2^(n+1)*(B*Q^(n+1)+H)*latticeMass) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) hs) growth (add_nonneg (mul_nonneg bn (pow_nonneg uq _)) hn) (by positivity))
        latticeMass_nonneg) an
      _ = _ := by dsimp only [factor]; ring
  intro s hs x hx
  change ‖iteratedFDeriv ℝ s (FiniteDepthFourier.series (tail f) W - fun _ => z) x‖ ≤ _
  have regular : ContDiffAt ℝ s (FiniteDepthFourier.series (tail f) W) x :=
    (sm.1.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast hs)
  rw [sub_eq_add_neg,iteratedFDeriv_add_apply (f := FiniteDepthFourier.series (tail f) W) (g := -(fun _ : E => z)) regular contDiffAt_const.neg,iteratedFDeriv_neg_apply]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  apply (add_le_add (jseries s hs x hx) (cj s hs x hx)).trans
  have bs : B ≤ B*Q^(n+1)+H := (le_mul_of_one_le_right bn (one_le_pow₀ q1)).trans (le_add_of_nonneg_right hn)
  rw [add_mul,one_mul]
  exact add_le_add_left bs _

end
end Conformal49.GuardedFourier
