import Schlafli.GeometricForcingBounds
import Schlafli.GeometricInputRegularity
import Schlafli.MovingCoefficientJetGuard

namespace Schlafli.GeometricJetForcing
open Set GeometricForcingCoefficients NewtonSourceProducts RealCauchyRightInverse
open ThreeMovingPencil ThreeMovingGeometry MovingEvolution
open scoped ContDiff BigOperators Schlafli.MovingCoefficientJetGuard
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
attribute [local irreducible] ThreeMovingPencil.pivot ThreeMovingPencil.time

abbrev Bundle := Jet × ℝ
def alpha (v : Bundle) := 1+v.1.1*v.2

theorem weights (O : Set Bundle)
    (piv : ∀ v∈O, 2<(pivot v.1).det) (tim : ∀ v∈O, 4<(ThreeMovingPencil.time v.1).det)
    (pos : ∀ v∈O,0<alpha v) :
    (∀ i p : Fin 3, ContDiffOn ℝ ∞ (fun v : Bundle => offCoefficient v.1 (alpha v) i p) O) ∧
    (∀ i p l : Fin 3, ContDiffOn ℝ ∞ (fun v : Bundle => diagCoefficient v.1 (alpha v) i p l) O) := by
  have a : ContDiff ℝ ∞ alpha := contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul contDiff_snd)
  have h₀ : ContDiffOn ℝ ∞ (fun v : Bundle => v.1.1) O := (contDiff_fst.comp contDiff_fst).contDiffOn
  have h₁ (l : Fin 2) (i p : Fin 3) : ContDiffOn ℝ ∞ (fun v : Bundle => v.1.2.1 l i p) O :=
    ((contDiff_apply ℝ ℝ p).comp ((contDiff_apply ℝ _ i).comp ((contDiff_apply ℝ _ l).comp
      (contDiff_snd.fst.comp contDiff_fst)))).contDiffOn
  have h₂ (l : Fin 2) (i p k : Fin 3) : ContDiffOn ℝ ∞ (fun v : Bundle => v.1.2.2 l i p k) O :=
    ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ _ p).comp ((contDiff_apply ℝ _ i).comp
      ((contDiff_apply ℝ _ l).comp (contDiff_snd.snd.comp contDiff_fst))))).contDiffOn
  obtain ⟨mx,inv⟩ := GeometricInputRegularity.coefficient_factors (Ω:=O) (n:=∞)
    (fun v : Bundle => v.1) h₀ h₁ h₂ (by simpa only using piv) (by simpa only using tim)
  exact ⟨fun i p => (inv i p).div a.contDiffOn (fun v hv => (pos v hv).ne'),
    fun i p l => ((inv i p).mul (mx p (.inr l))).neg.div a.contDiffOn (fun v hv => (pos v hv).ne')⟩

/-- Coefficients, denominator and derivatives of the raw error combine on
the actual physical domain. Only the underlying guarded geometric jet
bundle, and the amplitude bounds on the raw entries, are inputs. -/
theorem real_forcing {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : Set X) (op : IsOpen D) (T h : I → ℝ) (ht : ∀ i,0≤T i) (hh : ∀ i,0≤h i)
    (Z : I → X → Bundle) (E : I → X → J3) (K O : Set Bundle)
    (hK : IsCompact K) (ho : IsOpen O) (incl : K ⊆ O)
    (piv : ∀ v∈O, 2<(pivot v.1).det) (tim : ∀ v∈O,4<(ThreeMovingPencil.time v.1).det)
    (pos : ∀ v∈O,0<alpha v) (hz : ∀ i,ContDiff ℝ ∞ (Z i))
    (image : ∀ i x,x ∈ D → Z i x ∈ K)
    (grow : ∀ m : ℕ,∃ C : ℝ,0≤C ∧ ∀ i x,x∈D → ‖iteratedFDeriv ℝ m (Z i) x‖ ≤ C*(T i)^m)
    (k : ℕ) (e : ∀ p q, Bounds T h D k (fun i x => E i x p q)) (l : Fin 3) :
    Bounds T h D k (fun i x => source (Z i x).1 (fun p q => E i x p q/(2*alpha (Z i x))) l) := by
  have lift (f : Bundle → ℝ) (hf : ContDiffOn ℝ ∞ f O) : Bounds T (fun _=>1) D k (fun i => f ∘ Z i) := by
    refine ⟨fun i => hf.comp (hz i).contDiffOn (fun x hx => incl (image i x hx)),fun j _ => ?_⟩
    obtain ⟨C,hC,b⟩ := NewtonGuardedComposition.composition T ht Z D K O hK ho incl f hf hz image grow j
    exact ⟨C,hC,fun i x hx => by simpa only [mul_one] using b i x hx⟩
  obtain ⟨off,diag⟩ := weights O piv tim pos
  exact GeometricForcingBounds.forcing op ht hh (fun i x => (Z i x).1)
    (fun i x => alpha (Z i x)) E
    (fun i p => lift (fun v : Bundle => offCoefficient v.1 (alpha v) i p) (off i p))
    (fun i p k => lift (fun v : Bundle => diagCoefficient v.1 (alpha v) i p k) (diag i p k)) e l

#print axioms real_forcing
end
end Schlafli.GeometricJetForcing
