import Schlafli.TorusEvolutionEnergy
import Schlafli.GalerkinCompactness
import Mathlib.Analysis.Normed.Group.Tannery

namespace Schlafli.SmoothGalerkinLimit
open PhysicalGalerkin UnitAddTorus GalerkinCoercivity Set Filter MeasureTheory
open BoundedContinuousFunction
open scoped Topology NNReal
noncomputable section
abbrev Index := Comps × Mode
abbrev Time (a b : ℝ) := Icc a b
abbrev Trace (a b : ℝ) := Time a b →ᵇ ℂ
abbrev Slab (a b : ℝ) := C(Time a b × Space, ℂ)

/-- One subsequence converges in uniform time norm for every component and
every Fourier mode simultaneously. The time modulus is allowed to grow with
the frequency, as it does for first-order evolution. -/
theorem countable_extract {K : Type*} [Countable K] {a b : ℝ} (U : ℕ → K → Trace a b)
    (D Q : K → ℝ≥0) (norms : ∀ n k, ‖U n k‖ ≤ D k)
    (speed : ∀ n k, LipschitzWith (Q k) (U n k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : K → Trace a b,
      ∀ k, Tendsto (fun n => U (φ n) k) atTop (𝓝 (v k)) := by
  let S (k : K) := range (fun n => U n k)
  have ca (k : K) : IsCompact (closure (S k)) := by
    have eqc : Equicontinuous ((↑) : S k → Time a b → ℂ) := by
      intro t
      rw [Metric.equicontinuousAt_iff]
      intro ε he
      have hp : 0 < (Q k:ℝ)+1 := by positivity
      refine ⟨ε/((Q k:ℝ)+1),div_pos he hp,fun x hx p => ?_⟩
      obtain ⟨n,hn⟩ := p.property
      rw [←hn]
      have hh := (speed n k).dist_le_mul t x
      rw [dist_comm x t,lt_div_iff₀ hp] at hx
      exact hh.trans_lt (by nlinarith [show 0 ≤ dist t x from dist_nonneg])
    apply BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 (D k)) (isCompact_closedBall _ _) _ _ eqc
    rintro _ t ⟨n,rfl⟩
    simpa using ((U n k).norm_coe_le_norm t).trans (norms n k)
  have cs := isCompact_pi_infinite ca
  obtain ⟨v,_,φ,hφ,lim⟩ := cs.tendsto_subseq (x:=U) (fun n k => subset_closure (mem_range_self n))
  exact ⟨φ,hφ,v,tendsto_pi_nhds.mp lim⟩

def growth (k : Mode) : ℝ := 1+(max (k 0).natAbs (k 1).natAbs : ℕ)
theorem growth_pos (k : Mode) : 0 < growth k := by unfold growth; positivity
theorem growth_summable : Summable (fun k : Mode => ((growth k)^3)⁻¹) := by
  let e : Mode ≃ ℤ × ℤ := finTwoArrowEquiv ℤ
  exact (e.summable_iff.mpr (FourierSchur.latticeWeight_summable (d:=3) (by decide))).congr (fun k => by simp [growth,FourierSchur.latticeWeight,e,Function.comp_def,one_div,finTwoArrowEquiv])

/-- A single mode with a time-dependent amplitude, as a continuous field
on the entire closed space-time slab. -/
def waveTrace {a b : ℝ} (k : Mode) : Trace a b →L[ℂ] Slab a b :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun x => u x.1 * mFourier k x.2,
        (u.continuous.comp continuous_fst).mul ((mFourier k).continuous.comp continuous_snd)⟩
      map_add' := by intro u v; ext x; change (u x.1+v x.1)*mFourier k x.2=u x.1*mFourier k x.2+v x.1*mFourier k x.2; ring
      map_smul' := by intro c u; ext x; change (c*u x.1)*mFourier k x.2=c*(u x.1*mFourier k x.2); ring } 1 (by
        intro u; rw [one_mul]; apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        intro x
        change ‖u x.1 * mFourier k x.2‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul ((u.norm_coe_le_norm _)) (((mFourier k).norm_coe_le_norm _).trans_eq (mFourier_norm (n:=k)))
          (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))

def field {a b : ℝ} (u : Mode → Trace a b) (q : Mode → ℂ) : Slab a b :=
  ∑' k, q k • waveTrace k (u k)

/-- Uniform rapid Fourier estimates and one modal extraction give convergence
in uniform space-time norm after every polynomially growing multiplier. In
particular the same subsequence works for all spatial derivatives. -/
theorem all_multipliers {a b : ℝ} (U : ℕ → Index → Trace a b) (Q : Index → ℝ≥0)
    (speed : ∀ n k, LipschitzWith (Q k) (U n k))
    (rapid : ∀ s : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ n (i : Comps) k, ‖U n (i,k)‖ * growth k ^ s ≤ R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Index → Trace a b,
      (∀ k, Tendsto (fun n => U (φ n) k) atTop (𝓝 (v k))) ∧
      ∀ (i : Comps) (q : Mode → ℂ) (s : ℕ) (C : ℝ),
      (∀ k, ‖q k‖ ≤ C*growth k^s) →
      Tendsto (fun n => field (fun k => U (φ n) (i,k)) q) atTop (𝓝 (field (fun k => v (i,k)) q)) := by
  obtain ⟨R,hR,h⟩ := rapid 0
  obtain ⟨φ,hφ,v,conv⟩ := countable_extract U (fun _ => ⟨R,hR⟩) Q
    (fun n k => by simpa using h n k.1 k.2) speed
  refine ⟨φ,hφ,v,conv,fun i q s C cq => ?_⟩
  obtain ⟨B,hB,bound⟩ := rapid (s+3)
  have hC : 0 ≤ C := by
    have hh := cq (0 : Mode)
    simpa [growth] using (norm_nonneg _).trans hh
  apply tendsto_tsum_of_dominated_convergence (growth_summable.mul_left (C*B))
  · intro k
    exact (tendsto_const_nhds.smul ((waveTrace k).continuous.tendsto _ |>.comp (conv (i,k))))
  · filter_upwards with n k
    rw [norm_smul (q k) ((waveTrace k) (U (φ n) (i,k)))]
    have ww : ‖waveTrace k (U (φ n) (i,k))‖ ≤ ‖U (φ n) (i,k)‖ := by
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      change ‖U (φ n) (i,k) x.1 * mFourier k x.2‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul ((U (φ n) (i,k)).norm_coe_le_norm _) (((mFourier k).norm_coe_le_norm _).trans_eq (mFourier_norm (n:=k)))
        (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
    refine (mul_le_mul (cq k) ww (norm_nonneg _) (mul_nonneg hC (pow_nonneg (growth_pos _).le _))).trans ?_
    rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (growth_pos _) _)]
    have b := mul_le_mul_of_nonneg_left (bound (φ n) i k) hC
    rw [pow_add] at b
    nlinarith only [b]

#print axioms countable_extract
#print axioms all_multipliers
end
end Schlafli.SmoothGalerkinLimit