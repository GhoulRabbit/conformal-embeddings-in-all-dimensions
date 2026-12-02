import Conformal49.ConstraintIdentities
import Conformal49.ConstraintPropagation

/-! The geometric evolution equations together with their Cauchy data imply
the full metric identity on the cylinder. The solution itself is an input. -/
namespace Conformal49.AnalyticMetricConstraints

open Set Schlafli.DirectionalJetWords Conformal49.ConstraintIdentities
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
abbrev Space := Conformal49.ConstraintPropagation.Space
abbrev Domain := Space × ℝ
abbrev Scalar := Domain → ℝ
abbrev Index := Fin 3
def timeAxis : Domain := (0, 1)
def spaceAxis (a : Index) : Domain := (Pi.single a 1, 0)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Cylinder

structure Entries (X I : Type*) where
  tt : X × ℝ → ℝ
  mixed : I → X × ℝ → ℝ
  tangent : I → I → X × ℝ → ℝ

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def time : X × ℝ := (0,1)
def spatial (axes : I → X) (a : I) : X × ℝ := (axes a,0)

def Entries.christoffel (h : Entries X I) (axes : I → X) (a b : I) (z : X × ℝ) : ℝ :=
  (dir (spatial axes a) (h.mixed b) z + dir (spatial axes b) (h.mixed a) z -
    dir time (h.tangent a b) z) / 2

/-- A differentiable field with zero initial value and zero time rate on
an open cylinder vanishes there. -/
theorem integrate_time {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set X} {T : Set ℝ} (ho : IsOpen T)
    (hc : IsPreconnected T) (h₀ : (0 : ℝ) ∈ T) {f : X × ℝ → W}
    (df : ∀ z ∈ S ×ˢ T, DifferentiableAt ℝ f z)
    (init : ∀ x ∈ S, f (x, 0) = 0)
    (zeroRate : ∀ z ∈ S ×ˢ T, dir time f z = 0) :
    EqOn f 0 (S ×ˢ T) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  have hd (s) (hs : s ∈ T) : HasDerivAt (fun r => f (x,r)) 0 s := by
    have d : HasDerivAt (fun r => f (x,r)) (dir time f (x,s)) s :=
      (df (x,s) ⟨hx,hs⟩).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    rwa [zeroRate (x,s) ⟨hx,hs⟩] at d
  exact Conformal49.ConstraintPropagation.time_zero ho hc h₀ _ hd (init x hx) t ht

private theorem zero_dir {Ω : Set (X × ℝ)} (ho : IsOpen Ω) {f : X × ℝ → ℝ}
    (h : EqOn f 0 Ω) (v : X × ℝ) : EqOn (dir v f) 0 Ω := by
  intro z hz
  simpa [dir] using (dir_congr ho h v hz)

/-- The evolution pairings and slice identities give all metric entries
on the cylinder, for any chosen family of spatial directions. -/
theorem induced_metric (axes : I → X) {S : Set X} {T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hc : IsPreconnected T) (h₀ : (0 : ℝ) ∈ T) (F : X × ℝ → V) (h : Entries X I)
    (hf : ContDiffOn ℝ ∞ F (S ×ˢ T)) (h₁ : ContDiffOn ℝ ∞ h.tt (S ×ˢ T))
    (h₂ : ∀ a, ContDiffOn ℝ ∞ (h.mixed a) (S ×ˢ T))
    (h₃ : ∀ a b, ContDiffOn ℝ ∞ (h.tangent a b) (S ×ˢ T))
    (initTT : ∀ x ∈ S, errorField F h.tt time time (x,0) = 0)
    (initMix : ∀ a x, x ∈ S → errorField F (h.mixed a) time (spatial axes a) (x,0) = 0)
    (initTan : ∀ a b x, x ∈ S →
      errorField F (h.tangent a b) (spatial axes a) (spatial axes b) (x,0) = 0)
    (initAux : ∀ a b x, x ∈ S →
      auxField F (h.christoffel axes a b) time (spatial axes a) (spatial axes b) (x,0) = 0)
    (firstT : ∀ z ∈ S ×ˢ T, ⟪dir time (dir time F) z, dir time F z⟫ =
      dir time h.tt z / 2)
    (firstA : ∀ a z, z ∈ S ×ˢ T →
      ⟪dir time (dir time F) z, dir (spatial axes a) F z⟫ =
        dir time (h.mixed a) z - dir (spatial axes a) h.tt z / 2)
    (second : ∀ a b z, z ∈ S ×ˢ T →
      ⟪dir time (dir time F) z, dir (spatial axes a) (dir (spatial axes b) F) z⟫ =
        ⟪dir (spatial axes a) (dir time F) z, dir (spatial axes b) (dir time F) z⟫ +
        dir time (h.christoffel axes a b) z - dir (spatial axes a) (dir (spatial axes b) h.tt) z / 2) :
    ∀ z ∈ S ×ˢ T, ⟪dir time F z, dir time F z⟫ = h.tt z ∧
      (∀ a, ⟪dir time F z, dir (spatial axes a) F z⟫ = h.mixed a z) ∧
      (∀ a b, ⟪dir (spatial axes a) F z, dir (spatial axes b) F z⟫ = h.tangent a b z) := by
  let Ω := S ×ˢ T
  have ho : IsOpen Ω := hS.prod hT
  have diff {f : X × ℝ → ℝ} (s : ContDiffOn ℝ ∞ f Ω) (z) (hz : z ∈ Ω) :
      DifferentiableAt ℝ f z := (s.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have se (a b : X × ℝ) {g : X × ℝ → ℝ} (s : ContDiffOn ℝ ∞ g Ω) :
      ContDiffOn ℝ ∞ (errorField F g a b) Ω :=
    ((dir_smooth ho hf a).inner ℝ (dir_smooth ho hf b)).sub s
  have sg (a b) : ContDiffOn ℝ ∞ (h.christoffel axes a b) Ω :=
    (((dir_smooth ho (h₂ b) (spatial axes a)).add (dir_smooth ho (h₂ a) (spatial axes b))).sub
      (dir_smooth ho (h₃ a b) time)).div_const 2
  have sa (a b) : ContDiffOn ℝ ∞
      (auxField F (h.christoffel axes a b) time (spatial axes a) (spatial axes b)) Ω :=
    ((dir_smooth ho (dir_smooth ho hf (spatial axes b)) (spatial axes a)).inner ℝ
      (dir_smooth ho hf time)).sub (sg a b)
  have ett : EqOn (errorField F h.tt time time) 0 Ω :=
    integrate_time hT hc h₀ (diff (se _ _ h₁)) initTT fun z hz =>
      normal_rate ho hf hz (diff h₁ z hz) _ (firstT z hz)
  have em (a) : EqOn (errorField F (h.mixed a) time (spatial axes a)) 0 Ω := by
    apply integrate_time hT hc h₀ (diff (se _ _ (h₂ a))) (initMix a)
    intro z hz
    rw [mixed_rate ho hf hz (diff h₁ z hz) (diff (h₂ a) z hz) _ _ (firstA a z hz)]
    simpa only [Pi.zero_apply, zero_div] using
      congrArg (fun u : ℝ => u / 2) (zero_dir ho ett (spatial axes a) hz)
  have az (a b) : EqOn (auxField F (h.christoffel axes a b) time (spatial axes a) (spatial axes b)) 0 Ω := by
    apply integrate_time hT hc h₀ (diff (sa a b)) (initAux a b)
    intro z hz
    rw [auxiliary_rate ho hf h₁ hz (diff (sg a b) z hz) _ _ _ (second a b z hz)]
    simpa only [Pi.zero_apply, zero_div] using congrArg (fun u : ℝ => u / 2)
      (zero_dir ho (zero_dir ho ett (spatial axes b)) (spatial axes a) hz)
  have et (a b) : EqOn (errorField F (h.tangent a b) (spatial axes a) (spatial axes b)) 0 Ω := by
    apply integrate_time hT hc h₀ (diff (se _ _ (h₃ a b))) (initTan a b)
    intro z hz
    rw [tangent_rate ho hf hz (diff (h₃ a b) z hz) (diff (h₂ a) z hz)
      (diff (h₂ b) z hz)]
    have flip (k : I) : EqOn (errorField F (h.mixed k) (spatial axes k) time) 0 Ω := by
      intro y hy
      simpa [errorField, real_inner_comm] using em k hy
    change dir (spatial axes a) _ z + dir (spatial axes b) _ z -
      2 * auxField F (h.christoffel axes a b) time (spatial axes a) (spatial axes b) z = 0
    rw [zero_dir ho (flip b) (spatial axes a) hz, zero_dir ho (flip a) (spatial axes b) hz,
      az a b hz]
    simp
  intro z hz
  exact ⟨sub_eq_zero.mp (ett hz), fun a => sub_eq_zero.mp (em a hz),
    fun a b => sub_eq_zero.mp (et a b hz)⟩

end Cylinder

abbrev Entries := Cylinder.Entries Space Index

def Entries.christoffel (h : Entries) (a b : Index) (z : Domain) : ℝ :=
  Cylinder.Entries.christoffel h (fun i : Index => Pi.single i 1) a b z

/-- A differentiable scalar with zero initial value and zero time rate on
an open cylinder vanishes there. -/
theorem integrate_time {S : Set Space} {T : Set ℝ} (ho : IsOpen T)
    (hc : IsPreconnected T) (h₀ : (0 : ℝ) ∈ T) {f : Scalar}
    (df : ∀ z ∈ S ×ˢ T, DifferentiableAt ℝ f z)
    (init : ∀ x ∈ S, f (x, 0) = 0)
    (zeroRate : ∀ z ∈ S ×ˢ T, dir timeAxis f z = 0) :
    EqOn f 0 (S ×ˢ T) :=
  Cylinder.integrate_time ho hc h₀ df init zeroRate

/-- The two geometric evolution equations and the four sets of slice identities
give all ten metric entries on an open cylinder in four independent variables.
The result applies in particular to an analytic solution with values in ℝ⁹. -/
theorem induced_metric {S : Set Space} {T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hc : IsPreconnected T) (h₀ : (0 : ℝ) ∈ T) (F : Domain → V) (h : Entries)
    (hf : ContDiffOn ℝ ∞ F (S ×ˢ T)) (h₁ : ContDiffOn ℝ ∞ h.tt (S ×ˢ T))
    (h₂ : ∀ a, ContDiffOn ℝ ∞ (h.mixed a) (S ×ˢ T))
    (h₃ : ∀ a b, ContDiffOn ℝ ∞ (h.tangent a b) (S ×ˢ T))
    (initTT : ∀ x ∈ S, errorField F h.tt timeAxis timeAxis (x,0) = 0)
    (initMix : ∀ a x, x ∈ S → errorField F (h.mixed a) timeAxis (spaceAxis a) (x,0) = 0)
    (initTan : ∀ a b x, x ∈ S →
      errorField F (h.tangent a b) (spaceAxis a) (spaceAxis b) (x,0) = 0)
    (initAux : ∀ a b x, x ∈ S →
      auxField F (h.christoffel a b) timeAxis (spaceAxis a) (spaceAxis b) (x,0) = 0)
    (firstT : ∀ z ∈ S ×ˢ T, ⟪dir timeAxis (dir timeAxis F) z, dir timeAxis F z⟫ =
      dir timeAxis h.tt z / 2)
    (firstA : ∀ a z, z ∈ S ×ˢ T →
      ⟪dir timeAxis (dir timeAxis F) z, dir (spaceAxis a) F z⟫ =
        dir timeAxis (h.mixed a) z - dir (spaceAxis a) h.tt z / 2)
    (second : ∀ a b z, z ∈ S ×ˢ T →
      ⟪dir timeAxis (dir timeAxis F) z, dir (spaceAxis a) (dir (spaceAxis b) F) z⟫ =
        ⟪dir (spaceAxis a) (dir timeAxis F) z, dir (spaceAxis b) (dir timeAxis F) z⟫ +
        dir timeAxis (h.christoffel a b) z - dir (spaceAxis a) (dir (spaceAxis b) h.tt) z / 2) :
    ∀ z ∈ S ×ˢ T, ⟪dir timeAxis F z, dir timeAxis F z⟫ = h.tt z ∧
      (∀ a, ⟪dir timeAxis F z, dir (spaceAxis a) F z⟫ = h.mixed a z) ∧
      (∀ a b, ⟪dir (spaceAxis a) F z, dir (spaceAxis b) F z⟫ = h.tangent a b z) :=
  Cylinder.induced_metric (fun a : Index => Pi.single a 1) hS hT hc h₀ F h hf h₁ h₂ h₃
    initTT initMix initTan initAux firstT firstA second

#print axioms induced_metric
end
end Conformal49.AnalyticMetricConstraints
