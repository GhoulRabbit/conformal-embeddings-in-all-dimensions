import Schlafli.SeeleySupNorm

namespace Schlafli.SeeleyNewtonTorus
open Set Filter Function SeeleyCube NewtonTorusSmoothing
open scoped Topology ContDiff
noncomputable section

theorem pure_le_frechet (f : P → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 3) (k : ℕ) (x : P) :
    ‖derivative (fun y => (f y : ℂ)) i k x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  let L : ℝ →L[ℝ] P := ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) i
  let base := update x i 0
  let u := fun z : P => f (base+z)
  have hU : ContDiff ℝ ∞ u := hf.comp (contDiff_const.add contDiff_id)
  let F := u ∘ L
  have hF : ContDiff ℝ ∞ F := hU.comp L.contDiff
  have path (t : ℝ) : base + L t = update x i t := by
    funext d; by_cases h : d=i
    · subst i; simp [base,L]
    · simp [base,L,update_of_ne h,Pi.single_eq_of_ne h]
  have atx : base + L (x i) = x := by rw [path,update_eq_self]
  have curve : (fun t => (f (update x i t) : ℂ)) = Complex.ofRealCLM ∘ F := by
    funext t; change (f (update x i t) : ℂ) = (f (base + L t):ℂ); rw [path]
  unfold derivative
  rw [curve,iteratedDeriv_eq_iteratedFDeriv,Complex.ofRealCLM.iteratedFDeriv_comp_left hF.contDiffAt (SeeleyInterval.order k).le]
  change ‖((iteratedFDeriv ℝ k F (x i) (fun _ => (1:ℝ))) : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  have b (z : ℝ) : L z=Pi.single i z := rfl
  change ‖iteratedFDeriv ℝ k (u ∘ L) (x i) (fun _ => (1:ℝ))‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hU _ (SeeleyInterval.order k).le]
  change ‖iteratedFDeriv ℝ k (fun z : P => f (base+z)) (L (x i)) (fun _ => L 1)‖ ≤ _
  rw [iteratedFDeriv_comp_add_left,atx]
  simpa only [b,Pi.norm_single,norm_one,Finset.prod_const_one,mul_one] using
    (iteratedFDeriv ℝ k f x).le_opNorm (fun _ => L 1)

/-- On the actual unextended solving cube it suffices to bound the ordinary
real Fréchet derivatives of the matrix entry itself, including order zero. -/
theorem fixedDataFrechetSup (k : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ (v : ConcreteNewtonStage.Data) (i j : Fin 3)
    (A : ℝ), 0≤A → ContDiffOn ℝ ∞ (v i j) solveBall →
    (∀ l, l≤k → ∀ x∈domain, ‖iteratedFDeriv ℝ l (v i j) x‖ ≤ A) →
    normAt k (extendData v i j) ≤ C*A := by
  obtain ⟨C,hC,bd⟩ := fixedDataSup k
  refine ⟨C,hC,fun v i j A hA hs h => ?_⟩
  obtain ⟨g,hg,_,q⟩ := smoothRepresentativeGerm _ hs
  apply bd v i j A hA hs; intro d l hl x hx
  have e := q x hx
  have z : (v i j) =ᶠ[𝓝[univ] x] g := by simpa only [nhdsWithin_univ] using e
  have df : iteratedFDeriv ℝ l (v i j) x = iteratedFDeriv ℝ l g x := by
    simpa only [iteratedFDerivWithin_univ] using z.iteratedFDerivWithin_eq (𝕜:=ℝ) e.eq_of_nhds l
  have p := (continuous_const.update d continuous_id : Continuous (fun t => update x d t)).continuousAt (x:=x d)
  change Tendsto (fun t => update x d t) (𝓝 (x d)) (𝓝 (update x d (x d))) at p
  rw [update_eq_self] at p
  have ec : (fun t => (v i j (update x d t):ℂ)) =ᶠ[𝓝 (x d)] (fun t => (g (update x d t):ℂ)) :=
    (e.comp_tendsto p).mono fun t ht => congrArg Complex.ofReal ht
  change ‖iteratedDeriv l (fun t => (v i j (update x d t):ℂ)) (x d)‖ ≤ A
  rw [ec.iteratedDeriv_eq l]
  exact (pure_le_frechet g hg d l x).trans (df ▸ h l hl x hx)

#print axioms fixedDataFrechetSup
end
end Schlafli.SeeleyNewtonTorus
