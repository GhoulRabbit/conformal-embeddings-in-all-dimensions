import Schlafli.NashSmoothLimit
import Schlafli.CoordinateTransfer
import Schlafli.FourHamiltonSpeed
import Mathlib.Analysis.Convex.Deriv

namespace Schlafli.FourDimAnalysis

open Filter CoordinateTransfer NashSmoothLimit
open scoped Topology NNReal

noncomputable section

/-- Squared target length pairing for arbitrary tangent vectors. -/
def gram {n N : ℕ} (D : Vec n →L[ℝ] Vec N) (v w : Vec n) : ℝ :=
  ∑ k, D v k * D w k

/-- Smooth Newton series with summable derivative majorants have a unique
first jet limit. Pointwise vanishing of the actual metric residual yields a
smooth solution on one open neighborhood with positive conformal factor. -/
theorem solution_of_newton_series {n N : ℕ} {Ω : Set (Vec n)} {p : Vec n}
    {g : Vec n → Matrix (Fin n) (Fin n) ℝ}
    (ho : IsOpen Ω) (hp : p ∈ Ω)
    (F₀ : Vec n → Vec N) (a₀ : Vec n → ℝ)
    (u : ℕ → Vec n → Vec N) (b : ℕ → Vec n → ℝ)
    (hF₀ : ContDiff ℝ smoothOrder F₀) (ha₀ : ContDiff ℝ smoothOrder a₀)
    (hu : Controlled u) (hb : Controlled b)
    (hpos : 0 < solution a₀ b p)
    (hres : ∀ x ∈ Ω, ∀ v w : Vec n,
      Tendsto (fun j => gram (fderiv ℝ (stage F₀ u j) x) v w -
        stage a₀ b j x * (∑ i, ∑ k, g x i k * v i * w k)) atTop (𝓝 0)) :
    ∃ W : Set (Vec n), IsOpen W ∧ p ∈ W ∧ W ⊆ Ω ∧
      ContDiff ℝ smoothOrder (solution F₀ u) ∧ ContDiff ℝ smoothOrder (solution a₀ b) ∧
      (∀ x ∈ W, 0 < solution a₀ b x) ∧ ∀ x ∈ W, ∀ v w : Vec n,
      gram (fderiv ℝ (solution F₀ u) x) v w =
        solution a₀ b x * (∑ i, ∑ k, g x i k * v i * w k) := by
  obtain ⟨hF,hjet⟩ := seed_and_series F₀ u hF₀ hu
  obtain ⟨ha,hval⟩ := seed_and_series a₀ b ha₀ hb
  have eqn (x) (hx : x ∈ Ω) (v w : Vec n) :
      gram (fderiv ℝ (solution F₀ u) x) v w =
        solution a₀ b x * (∑ i, ∑ k, g x i k * v i * w k) := by
    have cg : Continuous (fun D : Vec n →L[ℝ] Vec N => gram D v w) := by
      unfold gram
      fun_prop
    have hg' := cg.continuousAt.tendsto.comp (hjet x).2
    have lim := hg'.sub ((hval x).1.mul_const (∑ i, ∑ k, g x i k * v i * w k))
    exact sub_eq_zero.mp (tendsto_nhds_unique lim (hres x hx v w))
  let W := Ω ∩ {x | 0 < solution a₀ b x}
  exact ⟨W,ho.inter (isOpen_lt continuous_const ha.continuous),⟨hp,hpos⟩,
    Set.inter_subset_left,hF,ha,fun x hx => hx.2,fun x hx => eqn x hx.1⟩

/-- Squared distance along a ray with speed at least c is strongly convex
as long as its acceleration is bounded by C on a ball with 2 R C ≤ c².
This argument uses genuine derivatives of the coordinate trajectory. -/
theorem flight_time_bound {n : ℕ} {T c R C ρ : ℝ}
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hC : 0 ≤ C) (small : 2*R*C ≤ c^2)
    (x v a : ℝ → Vec n)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun s => x s i) (v t i) t)
    (hv : ∀ t ∈ Set.Icc 0 T, ∀ i, HasDerivAt (fun s => v s i) (a t i) t)
    (ball : ∀ t ∈ Set.Icc 0 T, ∑ i, (x t i)^2 ≤ R^2)
    (speed : ∀ t ∈ Set.Icc 0 T, c^2 ≤ ∑ i, (v t i)^2)
    (acc : ∀ t ∈ Set.Icc 0 T, ∑ i, (a t i)^2 ≤ C^2)
    (enters : ∑ i, (x 0 i)^2 ≤ ρ^2) (ends : ∑ i, (x T i)^2 ≤ ρ^2) :
    c^2*T^2 ≤ 8*ρ^2 := by
  let S : ℝ → ℝ := fun t => ∑ i, (x t i)^2
  let P : ℝ → ℝ := fun t => ∑ i, 2*x t i*v t i
  let Q : ℝ → ℝ := fun t => ∑ i, (2*(v t i)^2 + 2*x t i*a t i)
  let D := Set.Icc 0 T
  have dS (t) (ht : t ∈ D) : HasDerivAt S (P t) t := by
    apply HasDerivAt.sum
    intro i _
    convert (hx t ht i).pow 2 using 1
    ring
  have dP (t) (ht : t ∈ D) : HasDerivAt P (Q t) t := by
    apply HasDerivAt.sum
    intro i _
    convert (((hx t ht i).const_mul 2).mul (hv t ht i)) using 1
    ring
  have lb (t) (ht : t ∈ D) : c^2 ≤ Q t := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x t) (a t)
    simp only [← pow_two] at cs
    have hsq := mul_le_mul (ball t ht) (acc t ht)
      (Finset.sum_nonneg fun i _ => sq_nonneg (a t i)) (sq_nonneg R)
    have pos : 0 ≤ R*C := mul_nonneg hR hC
    have hdot : -(R*C) ≤ ∑ i, x t i * a t i := by
      by_contra! hh
      nlinarith [mul_self_lt_mul_self pos (show R*C < -(∑ i, x t i*a t i) by linarith)]
    have eqn : Q t = 2*(∑ i, (v t i)^2) + 2*(∑ i, x t i*a t i) := by
      simp only [Q,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    rw [eqn]
    linarith [speed t ht]
  let G := fun t => S t - (c^2/2)*t^2
  let H := fun t => P t - c^2*t
  have dG (t) (ht : t ∈ D) : HasDerivAt G (H t) t := by
    convert (dS t ht).sub (((hasDerivAt_id' t).pow 2).const_mul (c^2/2)) using 1
    dsimp [G,H]
    ring
  have dH (t) (ht : t ∈ D) : HasDerivAt H (Q t - c^2) t := by
    simpa [H] using (dP t ht).sub ((hasDerivAt_id' t).const_mul (c^2))
  have cv : ConvexOn ℝ D G := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc ..)
    (fun t ht => (dG t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dG t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (dH t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (lb t (interior_subset ht)))
  have mid := cv.2 (show (0:ℝ) ∈ D from ⟨le_rfl,hT⟩) (show T ∈ D from ⟨hT,le_rfl⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  have sn (s : ℝ) : 0 ≤ S s := Finset.sum_nonneg fun i _ => sq_nonneg _
  change S 0 ≤ ρ^2 at enters
  change S T ≤ ρ^2 at ends
  simp only [G,smul_eq_mul,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),sub_zero] at mid
  nlinarith [sn ((1/2)*T)]

open FourSymbolStability FourHamiltonSpeed

abbrev Phase := Coeff × X
abbrev CoeffJet := X →L[ℝ] Coeff

private theorem quartic_smooth : ContDiff ℝ smoothOrder polynomial := by
  rw [← contDiffOn_univ]
  apply PivotRegularity.determinant_on (fun z : Phase => pencil z.1 z.2)
  intro i j
  unfold pencil
  apply ContDiffOn.sum
  intro k _
  rw [contDiffOn_univ]
  exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp
    (contDiff_fst : ContDiff ℝ smoothOrder (Prod.fst : Phase → Coeff)) i) j) k).mul
    (contDiff_pi.mp (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : Phase → X)) k)

/-- On the unit cosphere this polynomial agrees with the genuine Hamilton
velocity. Its extension to the ambient frequency space differentiates along
unit-frequency curves without a singular radial denominator. -/
def cosphereVelocity (z : Phase) : X := fun i =>
  gradient z i - 3 * polynomial z * z.2 i

theorem cosphereVelocity_eq (z : Phase) (hz : dot z.2 z.2 = 1) :
    cosphereVelocity z = velocity z.1 z.2 := by
  funext i
  exact (velocity_unit _ _ hz i).symm

private theorem cv_smooth : ContDiff ℝ smoothOrder cosphereVelocity := by
  have dq : ContDiff ℝ smoothOrder (fderiv ℝ polynomial) :=
    quartic_smooth.fderiv_right (by simp [smoothOrder])
  apply contDiff_pi.mpr
  intro i
  exact (dq.clm_apply contDiff_const).sub
    ((contDiff_const.mul quartic_smooth).mul
      (contDiff_pi.mp (contDiff_snd : ContDiff ℝ smoothOrder (Prod.snd : Phase → X)) i))

/-- The spatial covector derivative of the scalar Hamiltonian at unit
frequency, with B the derivative of the geometric coefficient field. -/
def spatialGradient (z : Phase) (B : CoeffJet) : X := fun i =>
  fderiv ℝ polynomial z (B (unitVector i),0)

/-- The momentum equation on the unit cosphere, obtained by projecting the
negative spatial gradient onto the tangent plane to the frequency sphere. -/
def angularRhs (z : Phase) (B : CoeffJet) : X := fun i =>
  -spatialGradient z B i + dot z.2 (spatialGradient z B) * z.2 i

/-- Acceleration in the position variables of the normalized Hamilton system. -/
def cosphereAcceleration (data : Phase × CoeffJet) : X :=
  fderiv ℝ cosphereVelocity data.1
    (data.2 (cosphereVelocity data.1), angularRhs data.1 data.2)

private theorem spatial_cont : Continuous (fun data : Phase × CoeffJet =>
    spatialGradient data.1 data.2) := by
  apply continuous_pi
  intro i
  exact ((quartic_smooth.continuous_fderiv (by simp [smoothOrder])).comp continuous_fst).clm_apply
    ((continuous_snd.clm_apply continuous_const).prodMk continuous_const)

private theorem acceleration_cont : Continuous cosphereAcceleration := by
  have han : Continuous (fun data : Phase × CoeffJet => angularRhs data.1 data.2) := by
    apply continuous_pi
    intro i
    unfold angularRhs dot
    apply Continuous.add ((continuous_apply i).comp spatial_cont).neg
    apply Continuous.mul
    · apply continuous_finset_sum
      intro j _
      exact ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).mul
        ((continuous_apply j).comp spatial_cont)
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  exact ((cv_smooth.continuous_fderiv (by simp [smoothOrder])).comp continuous_fst).clm_apply
    ((continuous_snd.clm_apply (cv_smooth.continuous.comp continuous_fst)).prodMk han)

theorem acceleration_is_derivative (z : ℝ → Phase) (B : CoeffJet) (t : ℝ)
    (hz : HasDerivAt z (B (cosphereVelocity (z t)),angularRhs (z t) B) t) :
    HasDerivAt (fun s => cosphereVelocity (z s)) (cosphereAcceleration (z t,B)) t :=
  ((cv_smooth.differentiable (by simp [smoothOrder]) (z t)).hasFDerivAt).comp_hasDerivAt t hz

/-- A compact coefficient-jet tube gives one acceleration constant for every
ray. The constant bounds Euclidean squared length as used by flight_time_bound. -/
theorem acceleration_on_compact {K : Set (Phase × CoeffJet)} (hk : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d ∈ K, (∑ i, (cosphereAcceleration d i)^2) ≤ C^2 := by
  have cont : Continuous (fun d : Phase × CoeffJet => ∑ i, (cosphereAcceleration d i)^2) :=
    continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp acceleration_cont).pow 2)
  obtain ⟨c,hc⟩ := hk.bddAbove_image cont.continuousOn
  refine ⟨max 1 c, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro d hd
  have h := hc (Set.mem_image_of_mem _ hd)
  have h1 : 1 ≤ max 1 c := le_max_left _ _
  have h2 : c ≤ max 1 c := le_max_right _ _
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ max 1 c by linarith)
  exact h.trans (h2.trans (by nlinarith))

/-- Along a spatial coordinate line, the covector derivative in Hamilton's
momentum equation is computed from the actual coefficient field. Positive
frequency homogeneity restores the factor r. -/
theorem raw_spatial_derivative (A : X → Coeff) (B : CoeffJet) (y η : X)
    (r : ℝ) (hr : 0 < r) (hu : dot η η = 1) (i : Fin 4) (hA : HasFDerivAt A B y) :
    HasDerivAt (fun t => normalized (A (along y (unitVector i) t)) (r • η))
      (r * spatialGradient (A y,η) B i) 0 := by
  have hline : HasDerivAt (along y (unitVector i)) (unitVector i) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa [along] using (((hasDerivAt_id' (0:ℝ)).mul_const (unitVector i j)).const_add (y j))
  have he : along y (unitVector i) 0 = y := by ext j; simp [along]
  have hf := hA.comp_hasDerivAt_of_eq _ hline he.symm
  have hp := (quartic_smooth.differentiable (by simp [smoothOrder]) (A y,η)).hasFDerivAt
  have hh := hp.comp_hasDerivAt_of_eq 0 (hf.prodMk (hasDerivAt_const 0 η)) (by simp [he])
  have hrad : radius η = 1 := by simp [radius,hu]
  simp_rw [normalized_scale _ hr]
  simpa only [normalized,hrad,one_pow,div_one,Function.comp_def,
    spatialGradient] using hh.const_mul r

/-- Differentiating the original, nonzero momentum divided by its Euclidean
length yields exactly its tangential Hamilton equation on the unit cosphere. -/
theorem raw_angular_derivative (ξ : ℝ → X) (t r : ℝ) (η : X)
    (A : Coeff) (B : CoeffJet) (hr : 0 < r) (hξ : ξ t = r • η) (hu : dot η η = 1)
    (mom : HasDerivAt ξ ((-r) • spatialGradient (A,η) B) t) :
    HasDerivAt (fun s i => ξ s i / radius (ξ s)) (angularRhs (A,η) B) t := by
  let G := spatialGradient (A,η) B
  have dcoord (i : Fin 4) := hasDerivAt_pi.mp mom i
  have hradius : radius (ξ t) = r := by rw [hξ,radius_scale hr]; simp [radius,hu]
  have hS : HasDerivAt (fun s => dot (ξ s) (ξ s)) (-2*r^2*dot η G) t := by
    have hpart (i : Fin 4) := (dcoord i).mul (dcoord i)
    convert HasDerivAt.sum (u := Finset.univ) (fun i _ => hpart i) using 1
    simp only [hξ,Pi.smul_apply,smul_eq_mul,dot,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [G]
    ring
  have hs : dot (ξ t) (ξ t) = r^2 := by
    have h := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg (ξ t i)))
    change radius (ξ t)^2 = dot (ξ t) (ξ t) at h
    simpa only [hradius] using h.symm
  have hR : HasDerivAt (fun s => radius (ξ s)) (-r*dot η G) t := by
    have h := (Real.hasDerivAt_sqrt (x:=r^2) (pow_ne_zero _ hr.ne')).comp_of_eq t hS hs.symm
    convert h using 1
    rw [Real.sqrt_sq hr.le]
    field_simp
    ring
  apply hasDerivAt_pi.mpr
  intro i
  convert (dcoord i).div hR (by rw [hradius]; exact hr.ne') using 1
  rw [hradius,hξ]
  simp only [angularRhs,Pi.smul_apply,smul_eq_mul, G]
  field_simp
  ring

/-- For the actual determinant Hamiltonian at the reference coefficients,
a common outer radius and positive lower flight time exclude every return
of a normalized bicharacteristic to the inner ball. The first coefficient
jets have a prescribed uniform bound; their higher derivatives are free. -/
def EscapeInBall (center : Coeff) (L : ℝ) : Prop :=
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ T₀ : ℝ, 0 < T₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
    ∃ V ∈ 𝓝 center,
      ∀ (T : ℝ) (x : ℝ → X) (z : ℝ → Phase) (B : ℝ → CoeffJet),
      T₀ ≤ T →
      (∀ t ∈ Set.Icc 0 T, (z t).1 ∈ V) →
      (∀ t ∈ Set.Icc 0 T, dot (z t).2 (z t).2 = 1) →
      (∀ t ∈ Set.Icc 0 T, ‖B t‖ ≤ L) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (cosphereVelocity (z t)) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt z
        (B t (cosphereVelocity (z t)),angularRhs (z t) (B t)) t) →
      (∀ t ∈ Set.Icc 0 T, ∑ i, (x t i)^2 ≤ R^2) →
      (∑ i, (x 0 i)^2 ≤ ρ^2) → ρ^2 < ∑ i, (x T i)^2

theorem uniform_escape_in_ball_at {center : Coeff} (speed : SpeedNeighborhood center) (L : ℝ) :
    EscapeInBall center L := by
  obtain ⟨c,hc,hspeed⟩ := speed
  let V := {A : Coeff | ∀ ξ : X, ξ ≠ 0 → c < radius (velocity A ξ)} ∩
    Metric.closedBall center 1
  have hV : V ∈ 𝓝 center := inter_mem hspeed (Metric.closedBall_mem_nhds _ zero_lt_one)
  let K := (Metric.closedBall center 1 ×ˢ Metric.closedBall (0:X) 1) ×ˢ
    Metric.closedBall (0:CoeffJet) L
  have hk : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
    (isCompact_closedBall _ _)
  obtain ⟨C,hC,bdd⟩ := acceleration_on_compact hk
  let R := c^2/(2*(C+1))
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : 2*R*C ≤ c^2 := by
    have eqn : 2*R*(C+1) = c^2 := by dsimp [R]; field_simp; ring
    nlinarith
  refine ⟨c,R,hc,hR,?_⟩
  intro T₀ hT₀
  let ρ := min R (c*T₀/4)
  have hρ : 0 < ρ := lt_min hR (by positivity)
  refine ⟨ρ,hρ,min_le_left _ _,V,hV,?_⟩
  intro T x z B hT hcV hunit hB dx dz ball enters
  have kdata (t) (ht : t ∈ Set.Icc 0 T) : (z t,B t) ∈ K := by
    refine ⟨⟨(hcV t ht).2,?_⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h := Finset.single_le_sum (f := fun j => (z t).2 j * (z t).2 j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change _ ≤ dot (z t).2 (z t).2 at h
      rw [hunit t ht] at h
      rw [Real.norm_eq_abs]
      apply abs_le_of_sq_le_sq _ zero_le_one
      simpa [pow_two] using h
    · simpa [Metric.mem_closedBall,dist_zero_right] using hB t ht
  have speed (t) (ht : t ∈ Set.Icc 0 T) : c^2 ≤ ∑ i, (cosphereVelocity (z t) i)^2 := by
    rw [cosphereVelocity_eq _ (hunit t ht)]
    have hn : (z t).2 ≠ 0 := by
      intro hh
      have hu := hunit t ht
      simp [hh,dot] at hu
    have lb := (hcV t ht).1 _ hn
    let w := velocity (z t).1 (z t).2
    have sq := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => mul_self_nonneg (w i)))
    change (radius w)^2 = dot w w at sq
    change c < radius w at lb
    change c^2 ≤ ∑ i, (w i)^2
    simp only [dot,← pow_two] at sq
    rw [← sq]
    exact pow_le_pow_left₀ hc.le lb.le 2
  apply lt_of_not_ge
  intro hclose
  have bound := flight_time_bound (hT₀.le.trans hT) hR.le hC hsmall x
    (fun t => cosphereVelocity (z t)) (fun t => cosphereAcceleration (z t,B t))
    (fun t ht => hasDerivAt_pi.mp (dx t ht))
    (fun t ht => hasDerivAt_pi.mp (acceleration_is_derivative _ _ _ (dz t ht)))
    ball speed (fun t ht => bdd _ (kdata t ht)) enters hclose
  have smallρ : ρ ≤ c*T₀/4 := min_le_right _ _
  have ht' := mul_le_mul_of_nonneg_left hT hc.le
  have hh : 4*ρ ≤ c*T := by linarith
  have hs := mul_self_le_mul_self (show 0 ≤ 4*ρ by positivity) hh
  nlinarith [sq_pos_of_pos hρ]

theorem uniform_escape_in_ball (L : ℝ) : EscapeInBall FourSymbolStability.base L :=
  uniform_escape_in_ball_at uniform_nonzero_speed L

private theorem freq_bound {η : X} (hu : dot η η = 1) : η ∈ Metric.closedBall (0:X) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h := Finset.single_le_sum (f := fun j => η j * η j)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change _ ≤ dot η η at h
  rw [hu] at h
  exact abs_le_of_sq_le_sq (by simpa [pow_two] using h) zero_le_one

/-- A single pair of spatial and temporal cutoffs works for all nearby
coefficient fields with bounded first derivative. On the entire time band
[τ,2τ], an orbit starting in the inner ball ends outside that ball. The
intermediate outer-ball containment is proved from the Hamilton speed bound. -/
def EscapeAfterCutoff (center : Coeff) (L : ℝ) : Prop :=
    ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ ∃ V ∈ 𝓝 center,
      ∀ (T : ℝ) (x : ℝ → X) (z : ℝ → Phase) (B : ℝ → CoeffJet),
      T ∈ Set.Icc τ (2*τ) →
      (∀ t ∈ Set.Icc 0 T, (z t).1 ∈ V) →
      (∀ t ∈ Set.Icc 0 T, dot (z t).2 (z t).2 = 1) →
      (∀ t ∈ Set.Icc 0 T, ‖B t‖ ≤ L) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (cosphereVelocity (z t)) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt z
        (B t (cosphereVelocity (z t)),angularRhs (z t) (B t)) t) →
      (∑ i, (x 0 i)^2 ≤ ρ^2) → ρ^2 < ∑ i, (x T i)^2

theorem uniform_escape_at {center : Coeff} (speed : SpeedNeighborhood center) (L : ℝ) :
    EscapeAfterCutoff center L := by
  obtain ⟨c,R,_,hR,flight⟩ := uniform_escape_in_ball_at speed L
  let K := Metric.closedBall center 1 ×ˢ Metric.closedBall (0:X) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M₀,hM₀⟩ := hk.bddAbove_image cv_smooth.continuous.norm.continuousOn
  let M := max 1 M₀
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let τ := R/(8*M)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨r,hr,_,V,hV,escape⟩ := flight τ hτ
  let ρ := min r (R/4)
  have hρ : 0 < ρ := lt_min hr (by positivity)
  refine ⟨τ,ρ,hτ,hρ,V ∩ Metric.closedBall center 1,
    inter_mem hV (Metric.closedBall_mem_nhds _ zero_lt_one),?_⟩
  intro T x z B time coeff unit jet dx dz enters
  have vbound (t) (ht : t ∈ Set.Icc 0 T) : ‖cosphereVelocity (z t)‖ ≤ M :=
    (hM₀ (Set.mem_image_of_mem _ (show z t ∈ K from ⟨(coeff t ht).2,freq_bound (unit t ht)⟩))).trans
      (le_max_right _ _)
  have enters' : ∑ i, (x 0 i)^2 ≤ r^2 :=
    enters.trans (pow_le_pow_left₀ hρ.le (min_le_left _ _) 2)
  have x0 (i : Fin 4) : ‖x 0 i‖ ≤ ρ := by
    have h := Finset.single_le_sum (f := fun j => (x 0 j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (h.trans enters) hρ.le
  have move := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (dx t ht).hasDerivWithinAt) (fun t ht => vbound t (Set.Ico_subset_Icc_self ht))
  have budget : M*(2*τ) = R/4 := by dsimp [τ]; field_simp; ring
  have outer (t) (ht : t ∈ Set.Icc 0 T) : ∑ i, (x t i)^2 ≤ R^2 := by
    have disp := move t ht
    rw [sub_zero] at disp
    have d := disp.trans (mul_le_mul_of_nonneg_left (ht.2.trans time.2) hM.le)
    rw [budget] at d
    have bound (i : Fin 4) : (x t i)^2 ≤ (R/2)^2 := by
      have hdiff := (norm_le_pi_norm (x t-x 0) i).trans d
      change ‖x t i-x 0 i‖ ≤ R/4 at hdiff
      have tri : ‖x t i‖ ≤ ‖x t i-x 0 i‖ + ‖x 0 i‖ := by simpa only [sub_add_cancel] using norm_add_le (x t i-x 0 i) (x 0 i)
      have u : ‖x t i‖ ≤ R/2 := by linarith [x0 i,show ρ ≤ R/4 from min_le_right _ _]
      have := pow_le_pow_left₀ (norm_nonneg _) u 2
      simpa [Real.norm_eq_abs,sq_abs] using this
    calc
      _ ≤ ∑ _ : Fin 4, (R/2)^2 := Finset.sum_le_sum fun i _ => bound i
      _ = _ := by simp; ring
  have result := escape T x z B time.1 (fun t ht => (coeff t ht).1) unit jet dx dz outer enters'
  exact (pow_le_pow_left₀ hρ.le (min_le_left _ _) 2).trans_lt result

theorem uniform_escape (L : ℝ) : EscapeAfterCutoff FourSymbolStability.base L :=
  uniform_escape_at uniform_nonzero_speed L

/-- The original Hamilton equations for q_A(x,ξ) = det M(A(x),ξ) / |ξ|³.
Both velocities here are genuine partial derivatives of this scalar
Hamiltonian. Along a nonzero-frequency orbit the fixed time cutoffs
separate the two copies of the same spatial ball. -/
def HamiltonTimeCutoff (center : Coeff) (L : ℝ) : Prop :=
    ∃ τ ρ : ℝ, 0 < τ ∧ 0 < ρ ∧ ∃ V ∈ 𝓝 center,
      ∀ (T : ℝ) (A : X → Coeff) (B : ℝ → CoeffJet) (x ξ : ℝ → X),
      T ∈ Set.Icc τ (2*τ) →
      (∀ t ∈ Set.Icc 0 T, A (x t) ∈ V) →
      (∀ t ∈ Set.Icc 0 T, HasFDerivAt A (B t) (x t)) →
      (∀ t ∈ Set.Icc 0 T, ‖B t‖ ≤ L) →
      (∀ t ∈ Set.Icc 0 T, ξ t ≠ 0) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (velocity (A (x t)) (ξ t)) t) →
      (∀ t ∈ Set.Icc 0 T, HasDerivAt ξ (fun i =>
        - deriv (fun s => normalized (A (along (x t) (unitVector i) s)) (ξ t)) 0) t) →
      (∑ i, (x 0 i)^2 ≤ ρ^2) → ρ^2 < ∑ i, (x T i)^2

theorem hamilton_time_cutoff_at {center : Coeff} (speed : SpeedNeighborhood center) (L : ℝ) :
    HamiltonTimeCutoff center L := by
  obtain ⟨τ,ρ,hτ,hρ,V,hV,escape⟩ := uniform_escape_at speed L
  refine ⟨τ,ρ,hτ,hρ,V,hV,?_⟩
  intro T A B x ξ times coeff dA bdd nonzero dx dξ enters
  let r := fun t => radius (ξ t)
  let η := fun t i => ξ t i / r t
  let z : ℝ → Phase := fun t => (A (x t),η t)
  have positive (t) (ht : t ∈ Set.Icc 0 T) : 0 < r t := by
    apply Real.sqrt_pos_of_pos
    obtain ⟨i,hi⟩ : ∃ i, ξ t i ≠ 0 := by
      by_contra! h
      exact nonzero t ht (funext h)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (ξ t j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have raw (t) (ht : t ∈ Set.Icc 0 T) : ξ t = r t • η t := by
    ext i
    simp only [η,Pi.smul_apply,smul_eq_mul]
    field_simp [(positive t ht).ne']
  have unit (t) (ht : t ∈ Set.Icc 0 T) : dot (η t) (η t) = 1 := by
    have sq := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_self_nonneg (ξ t i)))
    change (r t)^2 = dot (ξ t) (ξ t) at sq
    have scale : dot (η t) (η t) = dot (ξ t) (ξ t) / (r t)^2 := by
      simp only [dot,η,Finset.sum_div,div_mul_div_comm,pow_two]
    rw [scale,← sq]
    exact div_self (pow_ne_zero _ (positive t ht).ne')
  have sameV (t) (ht : t ∈ Set.Icc 0 T) :
      velocity (A (x t)) (ξ t) = cosphereVelocity (z t) := by
    rw [cosphereVelocity_eq (z t) (unit t ht)]
    change velocity (A (x t)) (ξ t) = velocity (A (x t)) (η t)
    calc
      _ = velocity (A (x t)) (r t • η t) := congrArg _ (raw t ht)
      _ = _ := velocity_scale _ (positive t ht) _ (unit t ht)
  have xder (t) (ht : t ∈ Set.Icc 0 T) : HasDerivAt x (cosphereVelocity (z t)) t :=
    (sameV t ht) ▸ (dx t ht)
  apply escape T x z B times coeff unit bdd xder _ enters
  intro t ht
  have mom : HasDerivAt ξ ((-r t) • spatialGradient (z t) (B t)) t := by
    convert dξ t ht using 1
    ext i
    have h := (raw_spatial_derivative A (B t) (x t) (η t) (r t) (positive t ht)
      (unit t ht) i (dA t ht)).deriv
    rw [← raw t ht] at h
    simp [h,Pi.smul_apply,smul_eq_mul,z]
  exact ((dA t ht).comp_hasDerivAt t (xder t ht)).prodMk
    (raw_angular_derivative ξ t (r t) (η t) (A (x t)) (B t) (positive t ht)
      (raw t ht) (unit t ht) mom)

theorem hamilton_time_cutoff (L : ℝ) : HamiltonTimeCutoff FourSymbolStability.base L :=
  hamilton_time_cutoff_at uniform_nonzero_speed L

/-- The reference pencil in the precise Euclidean-space convention of the
regular-sector construction, with rows Q_i ξ. All coefficient entries and
all four covector coordinates are the existing reference data. -/
def euclideanDeterminant (Q : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Matrix.det (fun i j => ∑ k, Q i j k * ξ k)

/-- The determinant regularity assumption of the 4-component regular-sector
solver holds on the entire punctured Euclidean dual space. -/
theorem euclidean_reference_regular (ξ : EuclideanSpace ℝ (Fin 4)) (hn : ξ ≠ 0) :
    fderiv ℝ (euclideanDeterminant FourSymbolStability.base) ξ ≠ 0 := by
  let e := EuclideanSpace.equiv (Fin 4) ℝ
  let A := FourSymbolStability.base
  have hpos : e ξ ≠ 0 := fun h => hn (e.injective (h.trans e.map_zero.symm))
  have hnon := base_gradient_ne_zero (e ξ) hpos
  intro hzero
  apply hnon
  funext i
  let v := e.symm (unitVector i)
  have harg := (hasFDerivAt_const A ξ).prodMk e.toContinuousLinearMap.hasFDerivAt
  have comp := (quartic_smooth.differentiable (by simp [smoothOrder]) (A,e ξ)).hasFDerivAt.comp (f := fun y : EuclideanSpace ℝ (Fin 4) => (A,e y)) ξ harg
  change fderiv ℝ (polynomial ∘ fun y => (A,e y)) ξ = 0 at hzero
  rw [comp.fderiv] at hzero
  have he := congrArg (fun D : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ => D v) hzero
  simpa [gradient,v] using he

theorem euclidean_cosphere_hypotheses :
    let K := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    IsCompact K ∧ (0 : EuclideanSpace ℝ (Fin 4)) ∉ K ∧
    ∀ ξ ∈ K, euclideanDeterminant FourSymbolStability.base ξ = 0 →
      fderiv ℝ (euclideanDeterminant FourSymbolStability.base) ξ ≠ 0 := by
  dsimp only
  refine ⟨isCompact_sphere _ _,by simp,?_⟩
  intro ξ hξ _
  exact euclidean_reference_regular ξ (fun h => by simp [h] at hξ)

#print axioms euclidean_cosphere_hypotheses
#print axioms hamilton_time_cutoff
#print axioms raw_angular_derivative
#print axioms raw_spatial_derivative
#print axioms uniform_escape

#print axioms acceleration_on_compact
#print axioms acceleration_is_derivative
#print axioms solution_of_newton_series
#print axioms flight_time_bound
end
end Schlafli.FourDimAnalysis
