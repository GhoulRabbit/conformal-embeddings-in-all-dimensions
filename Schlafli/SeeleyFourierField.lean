import Schlafli.SeeleyPeriodicJets
import Schlafli.SeeleyRawJets

namespace Schlafli.SeeleyNewtonTorus
open SeeleyCube PhysicalMixedEnergy NewtonTorusSmoothing NewtonFourierTail TorusPhysicalNorm
open scoped ContDiff
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

private theorem shift_sum (j : Fin 3) (t s : ℝ) :
    shift j (t-s) + shift j s = shift j t := by
  funext i; by_cases h : i=j
  · subst i; simp [shift]
  · simp [shift,Pi.single_eq_of_ne h]

theorem tile_derivative (f g : P → ℂ) (hf : inside f) (hg : inside g) (j : Fin 3)
    (d : ∀ x t, HasDerivAt (fun s => f (Function.update x j s)) (g (Function.update x j t)) t)
    (z : Torus) (s : ℝ) : HasDerivAt (fun r => tile f (shift j r + z)) (tile g (shift j s+z)) s := by
  have p : HasDerivAt (fun r : ℝ => r-s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
  have h := tile_derivative_zero f g hf hg j d (shift j s+z)
  have h' : HasDerivAt (fun r => tile f (shift j r+(shift j s+z))) (tile g (shift j s+z)) (s-s) := by simpa using h
  simpa only [Function.comp_def,one_smul,← add_assoc,shift_sum] using h'.scomp (h:=fun r : ℝ => r-s) s p

def tiledJet {j : Fin 3} {f : P → ℂ} (a : Pure j (raw f)) (k : ℕ) : Field :=
  (unitI⁻¹)^k • (⟨tile (a.v k),tile_cont _ (a.cont k)⟩ : Field)

theorem actualField (f : P → ℂ) (hf : Continuous f) (j : Fin 3) (a : Pure j (raw f)) :
    tiledJet a 0 = field f hf := by
  ext z
  simp only [tiledJet,pow_zero,one_smul,ContinuousMap.coe_mk,a.zero]
  rfl

theorem nextPartial {j : Fin 3} {f : P → ℂ} (a : Pure j (raw f)) (k : ℕ) :
    Partial j (tiledJet a k) (tiledJet a (k+1)) := by
  apply partial_of_pointwise; intro z t
  have h := tile_derivative _ _ (raw_supported f j a k) (raw_supported f j a (k+1)) j (a.d k) z t
  have c : unitI ≠ 0 := by unfold unitI; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have eq : unitI * ((unitI⁻¹)^(k+1)) = (unitI⁻¹)^k := by rw [pow_succ']; field_simp
  simpa only [tiledJet,ContinuousMap.smul_apply,ContinuousMap.coe_mk,smul_eq_mul,←mul_assoc,eq]
    using h.const_smul ((unitI⁻¹)^k)

theorem tiledIterated (f : P → ℂ) (hf : Continuous f) (j : Fin 3) (a : Pure j (raw f)) (k : ℕ) :
    Iterated (List.replicate k j) (field f hf) (tiledJet a k) := by
  induction k with
  | zero => rw [actualField f hf]; exact .nil _
  | succ k ih => simpa only [List.replicate_succ] using Iterated.cons ih (nextPartial a k)

/-- Every true smooth input yields finite energy in all actual Fourier
grades after the explicit fixed-cube extension, with exactly the Newton
driver's definition of the coefficient sequence. -/
theorem energy_field (f : P → ℂ) (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    Summable (mass k (coeff (field f hf.continuous))) := by
  let a := fun j => Classical.choice (rawPure f hf j)
  exact (sobolev_of_pure k _ (fun j => tiledJet (a j) k) (fun j => tiledIterated f hf.continuous j (a j) k)).1

#print axioms energy_field
end
end Schlafli.SeeleyNewtonTorus
