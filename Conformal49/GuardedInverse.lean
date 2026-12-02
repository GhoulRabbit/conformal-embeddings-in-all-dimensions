import Conformal49.GuardedTorus

/-! Uniform finite-loss bounds for the exact reduced right inverse.
The solution is chosen before its derivative order and its scale. -/
namespace Conformal49.GuardedInverse
open Set Filter Metric TorusFourier FrequencyGrid PeriodicParametrix ModeAtlas
open TorusGate VectorParametrix PhysicalJetBounds GuardedAtlas GuardedFourier
open Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 900000

private def data {x₀ : E} {ρ : ℝ} (q : BallChart.Chart x₀ ρ) (f : Fin 4 → E → ℝ)
    (sf : ∀ i, ContDiffOn ℝ ord (f i) (ball x₀ ρ)) : Data := fun i =>
  ⟨f i ∘ q.pos,(sf i).continuousOn.comp_continuous q.continuous q.inside⟩

private theorem data_smooth {x₀ : E} {ρ : ℝ} (q : BallChart.Chart x₀ ρ) (f : Fin 4 → E → ℝ)
    (sf : ∀ i, ContDiffOn ℝ ord (f i) (ball x₀ ρ)) (i : Fin 4) :
    ContDiff ℝ ord (data q f sf i ∘ descend) :=
  (sf i).comp_contDiff q.smooth (fun x => q.inside (descend x))

private theorem weighted_corrected {x₀ : E} {b ρ : ℝ} (d : BallChart.Chart x₀ b)
    (q : BallChart.Chart x₀ ρ) (χ : RF) (sc : ContDiff ℝ ord (χ ∘ descend)) (n : ℕ) {A : ℝ} (an : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      ∀ Q : ℝ, 1 ≤ Q → PacketBounds a 8 n Q A →
      ∀ (f : Fin 4 → E → ℝ) (sf : ∀ i, ContDiffOn ℝ ord (f i) (ball x₀ ρ)) (h : Data),
        (∀ j, ContDiff ℝ ord (h j ∘ descend)) → ‖h‖ ≤ 2*‖data q f sf‖ →
        (∀ i z, h i z + FiniteAtlasResponse.combined a (cut χ h) i (d.pos z) = f i (q.pos z)) →
      ∀ B H : ℝ, 0 ≤ B → 0 ≤ H → (∀ i x, x ∈ ball x₀ ρ → ‖f i x‖ ≤ B) →
        (∀ j, JetsOn (ball x₀ ρ) (f j) n H) →
        ∀ i, JetsOn univ (cut χ h i ∘ descend) n (C*(B*Q^n+H)) := by
  obtain ⟨P,pn,pull⟩ := PhysicalJetBounds.pullback (V := ℝ) isOpen_ball q.pos q.smooth q.inside n
  obtain ⟨T,tn,est⟩ := GuardedTorus.corrected d χ sc n an
  obtain ⟨U,un,mult⟩ := JetAlgebra.multiplier χ sc n
  refine ⟨U*T*(1+P),by positivity,?_⟩
  intro Ω G a inner op sg piv Q q1 w f sf h sh size eqn B H bn hn low high i
  have db : ‖data q f sf‖ ≤ B := (pi_norm_le_iff_of_nonneg bn).mpr fun j =>
    (ContinuousMap.norm_le _ bn).mpr fun z => low j (q.pos z) (q.inside z)
  have hj := est a inner op sg piv Q q1 w (data q f sf) h (data_smooth q f sf) sh size eqn B (P*H)
    bn (mul_nonneg pn hn) db (fun j => pull (f j) H hn (sf j) (high j)) i
  have qp := (zero_le_one.trans q1 : 0 ≤ Q)
  have pos : 0 ≤ B*Q^n := mul_nonneg bn (pow_nonneg qp _)
  have cap := mult (h i) (T*(B*Q^n+P*H)) (by positivity) (sh i) hj
  have bs : B*Q^n+P*H ≤ (1+P)*(B*Q^n+H) := by nlinarith only [hn,mul_nonneg pn pos]
  intro s hs x hx
  apply (cap s hs x hx).trans
  calc
    _ = (U*T)*(B*Q^n+P*H) := by ring
    _ ≤ (U*T)*((1+P)*(B*Q^n+H)) := mul_le_mul_of_nonneg_left bs (mul_nonneg un tn)
    _ = _ := by ring

private theorem estimate {x₀ : E} {b ρ : ℝ} (d : BallChart.Chart x₀ b)
    (q : BallChart.Chart x₀ ρ) (χ : RF) (sc : ContDiff ℝ ord (χ ∘ descend)) (n : ℕ) {A : ℝ} (an : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere),
      a.inner = b → IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      ∀ Q : ℝ, 1 ≤ Q → PacketBounds a 8 (n+8) Q A →
      ∀ (f : Fin 4 → E → ℝ) (sf : ∀ i, ContDiffOn ℝ ord (f i) (ball x₀ ρ)) (h : Data),
        (∀ j, ContDiff ℝ ord (h j ∘ descend)) → ‖h‖ ≤ 2*‖data q f sf‖ →
        (∀ i z, h i z + FiniteAtlasResponse.combined a (cut χ h) i (d.pos z) = f i (q.pos z)) →
      ∀ B D H : ℝ, 0 ≤ B → 0 ≤ D → 0 ≤ H → (∀ i x, x ∈ ball x₀ ρ → ‖f i x‖ ≤ B) →
        (∀ j, JetsOn (ball x₀ ρ) (f j) 8 D) → (∀ j, JetsOn (ball x₀ ρ) (f j) (n+8) H) →
        ∀ i, JetsOn (ball x₀ a.inner) (FiniteDepthInverse.combined a (cut χ h) i) n
          (C*(B*Q^(n+8)+D*Q^n+H)) := by
  obtain ⟨P,pn,lc⟩ := weighted_corrected d q χ sc 8 an
  obtain ⟨T,tn,hc⟩ := weighted_corrected d q χ sc (n+8) an
  refine ⟨4*factor A n*(P+T),mul_nonneg (mul_nonneg (by norm_num) (factor_nonneg an _)) (add_nonneg pn tn),?_⟩
  intro Ω G a inner op sg piv Q q1 w f sf h sh size eqn B D H bn dn hn low med high i
  have sm (j : Fin 4) := weighted_smooth χ (h j) sc (sh j)
  have qp := (zero_le_one.trans q1 : 0 ≤ Q)
  have wl : PacketBounds a 8 8 Q A := fun s hs => w s (by omega)
  have wm : PacketBounds a 8 n Q A := fun s hs => w s (by omega)
  have l := lc a inner op sg piv Q q1 wl f sf h sh size eqn B D bn dn low med
  have u := hc a inner op sg piv Q q1 w f sf h sh size eqn B H bn hn low high
  have cap := GuardedTorus.solution_jets a op sg piv q1 an wm (cut χ h) sm
    (show 0 ≤ P*(B*Q^8+D) by positivity) (show 0 ≤ T*(B*Q^(n+8)+H) by positivity) l u i
  let K := B*Q^(n+8)+D*Q^n+H
  have le1 : B*Q^(n+8)+D*Q^n ≤ K := le_add_of_nonneg_right hn
  have le2 : B*Q^(n+8)+H ≤ K := by dsimp only [K]; linarith [mul_nonneg dn (pow_nonneg qp n)]
  have le : P*(B*Q^8+D)*Q^n+T*(B*Q^(n+8)+H) ≤ (P+T)*K := by
    calc
      _ = P*(B*Q^(n+8)+D*Q^n)+T*(B*Q^(n+8)+H) := by rw [pow_add]; ring
      _ ≤ P*K+T*K := add_le_add (mul_le_mul_of_nonneg_left le1 pn) (mul_le_mul_of_nonneg_left le2 tn)
      _ = _ := by ring
  intro s hs x hx
  apply (cap s hs x hx).trans
  calc
    _ = (4*factor A n)*(P*(B*Q^8+D)*Q^n+T*(B*Q^(n+8)+H)) := by ring
    _ ≤ (4*factor A n)*((P+T)*K) := mul_le_mul_of_nonneg_left le (mul_nonneg (by norm_num) (factor_nonneg an _))
    _ = _ := by dsimp only [K]; ring

/-- The exact field solves the equations on the core and has uniform
physical estimates on the larger chart ball. -/
def Solves {Ω : Set E} {G : E → W} {x₀ : E} (a : Atlas Ω G x₀ Sphere)
    (ρ t : ℝ) (C : ℕ → ℝ → ℝ) : Prop :=
  ∀ f : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (f i) (ball x₀ ρ)) →
    ∃ u : Fin 4 → E → ℝ, (∀ i, ContDiffOn ℝ ord (u i) (ball x₀ a.inner)) ∧
      (∀ x ∈ ball x₀ t, ∀ i, reducedOperator G u x i = f i x) ∧
      ∀ n Q A B D H, 1 ≤ Q → 0 ≤ A → PacketBounds a 8 (n+8) Q A →
        0 ≤ B → 0 ≤ D → 0 ≤ H → (∀ i x, x ∈ ball x₀ ρ → ‖f i x‖ ≤ B) →
        (∀ j, JetsOn (ball x₀ ρ) (f j) 8 D) → (∀ j, JetsOn (ball x₀ ρ) (f j) (n+8) H) →
        ∀ i, JetsOn (ball x₀ a.inner) (u i) n (C n A*(B*Q^(n+8)+D*Q^n+H))

theorem on_balls {x₀ : E} {b ρ D : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (dn : 0 ≤ D) :
    ∃ t > 0, t ≤ min b ρ ∧ ∃ C : ℕ → ℝ → ℝ, (∀ n A, 0 ≤ C n A) ∧
    ∀ {Ω : Set E} {G : E → W} (a : Atlas Ω G x₀ Sphere), a.inner = b →
      IsOpen Ω → ContDiffOn ℝ ord G Ω → (∀ x ∈ Ω, (pivot G x).det ≠ 0) →
      (∀ j (k : Mode) i x, x ∈ ball x₀ a.inner →
        ‖a.defectAt (unitVector j) 8 (angles k) (radius k) i x‖ ≤ D/radius k^8) → Solves a ρ t C := by
  obtain ⟨χ,sc,near,gate⟩ := FiniteDepthGate.common x₀ b D dn
  obtain ⟨d⟩ := BallChart.exists_chart x₀ hb
  obtain ⟨q⟩ := BallChart.exists_chart x₀ hρ
  choose C cn control using fun (n : ℕ) (A : ℝ) => estimate d q χ sc n (le_max_left 0 A)
  have one : ∀ᶠ x in 𝓝 x₀, χ (descend x) = 1 :=
    (PeriodicJets.quotient.continuous.continuousAt (x := x₀)).tendsto near
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp ((one.and d.identity_near).and q.identity_near)
  let t := min s (min b ρ)
  refine ⟨t,lt_min hs (lt_min hb hρ),min_le_right ..,C,cn,?_⟩
  intro Ω G a inner op sg piv cap f sf
  subst b
  obtain ⟨h,sz,sh,inv⟩ := FiniteDepthCorrector.correct a op sg piv d χ sc
    (gate a rfl op sg piv d cap) (data q f sf) (data_smooth q f sf)
  have eqn (i : Fin 4) (z : Torus) : h i z + FiniteAtlasResponse.combined a (cut χ h) i (d.pos z) = f i (q.pos z) :=
    congrArg (fun y : Data => y i z) inv
  have input (i : Fin 4) := weighted_smooth χ (h i) sc (sh i)
  obtain ⟨su,sol⟩ := FiniteDepthInverse.combined_identity a op sg piv (cut χ h) input
  refine ⟨_,su,?_,?_⟩
  · intro x hx i
    have ax := sub (ball_subset_ball (min_le_left s (min a.inner ρ)) hx)
    have inside := ball_subset_ball ((min_le_right s (min a.inner ρ)).trans (min_le_left ..)) hx
    rw [sol x inside i]
    have z := eqn i (descend x)
    have dx : d.pos (descend x) = x := ax.1.2
    have qx : q.pos (descend x) = x := ax.2
    rw [dx,qx] at z
    change χ (descend x)*h i (descend x) + FiniteAtlasResponse.combined a (cut χ h) i x = _
    rwa [ax.1.1,one_mul]
  · intro n Q A B D H q1 an w bn dn hn low med high
    have w' : PacketBounds a 8 (n+8) Q (max 0 A) := (max_eq_right an).symm ▸ w
    exact control n A a rfl op sg piv Q q1 w' f sf h sh sz eqn B D H bn dn hn low med high

end
end Conformal49.GuardedInverse
