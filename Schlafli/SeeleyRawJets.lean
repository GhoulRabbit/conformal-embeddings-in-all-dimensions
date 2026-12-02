import Schlafli.SeeleyFundamental
import Schlafli.SeeleySmoothCube

namespace Schlafli.SeeleyNewtonTorus
open Set Filter Function SeeleyCube SeeleyInterval
open scoped Topology ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem centered_update (x : P) (j : Fin 3) (t : ℝ) :
    centered (update x j t) = update (centered x) j (64*t+1/2) := by
  funext l; by_cases h : l=j
  · subst l; simp [centered]
  · simp [centered,update_of_ne h]

theorem continuous_centered : Continuous centered :=
  continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add continuous_const

def rawJet (f : P → E) (j : Fin 3) (a : Pure j (cube (f ∘ chart))) : Pure j (raw f) where
  v k x := (64:ℝ)^k • a.v k (centered x)
  zero := by funext x; simp [a.zero,raw]
  cont k := ((a.cont k).comp continuous_centered).const_smul _
  bounded k := by
    obtain ⟨A,b⟩ := a.bounded k
    exact ⟨‖(64:ℝ)^k‖*A,fun x => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (b _) (norm_nonneg _))⟩
  d k x t := by
    have hd : HasDerivAt (fun s : ℝ => 64*s+1/2) 64 t := by
      simpa using ((hasDerivAt_id t).const_mul 64).add_const (1/2)
    have q := ((a.d k (centered x) (64*t+1/2)).scomp t hd).const_smul ((64:ℝ)^k)
    simpa only [centered_update,pow_succ,Function.comp_def,smul_smul] using q

theorem rawPure (f : P → E) (hf : ContDiff ℝ ∞ f) (j : Fin 3) : Nonempty (Pure j (raw f)) := by
  have h : ContDiff ℝ ∞ chart := contDiff_pi.mpr (fun i =>
    (((ContinuousLinearMap.proj i : P →L[ℝ] ℝ).contDiff).sub contDiff_const).div_const _)
  obtain ⟨a⟩ := smoothTensorPure _ (hf.comp h) j
  exact ⟨rawJet _ j a⟩

theorem raw_supported (f : P → E) (j : Fin 3) (a : Pure j (raw f)) (k : ℕ) (x : P) (i : Fin 3)
    (h : x i ≤ -1/4 ∨ 1/4 ≤ x i) : a.v k x = 0 := by
  have loc : raw f =ᶠ[𝓝 x] (0 : P → E) := by
    rcases h with hl|hr
    · have n : ∀ᶠ z in 𝓝 x, z i < -(3:ℝ)/128 :=
        (continuous_apply i).continuousAt.preimage_mem_nhds (gt_mem_nhds (by linarith : x i < -3/128))
      filter_upwards [n] with z hz; exact raw_zero f (Or.inl hz.le)
    · have n : ∀ᶠ z in 𝓝 x, (3:ℝ)/128 < z i :=
        (continuous_apply i).continuousAt.preimage_mem_nhds (lt_mem_nhds (by linarith : 3/128 < x i))
      filter_upwards [n] with z hz; exact raw_zero f (Or.inr hz.le)
  have cs : Continuous (fun t => update x j t) := continuous_const.update j continuous_id
  have tend : Tendsto (fun t => update x j t) (𝓝 (x j)) (𝓝 x) := by
    have h := cs.continuousAt (x:=x j)
    change Tendsto (fun t => update x j t) (𝓝 (x j)) (𝓝 (update x j (x j))) at h
    simpa only [update_eq_self] using h
  have e : (fun t => raw f (update x j t)) =ᶠ[𝓝 (x j)] (0:ℝ → E) := loc.comp_tendsto tend
  have tower (k : ℕ) : iteratedDeriv k (fun t => raw f (update x j t)) = fun t => a.v k (update x j t) := by
    induction k with
    | zero => simp [a.zero]
    | succ k ih => rw [iteratedDeriv_succ,ih]; funext t; exact (a.d k x t).deriv
  have z (n : ℕ) : iteratedDeriv n (0 : ℝ → E) = 0 := by
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ,ih]; funext t; exact deriv_const t (0:E)
  simpa only [tower,z,update_eq_self,Pi.zero_apply] using e.iteratedDeriv_eq k

#print axioms rawPure
#print axioms raw_supported
end
end Schlafli.SeeleyNewtonTorus
