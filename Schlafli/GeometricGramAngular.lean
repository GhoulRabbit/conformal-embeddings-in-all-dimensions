import Schlafli.EllipticDirectionControl

set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
namespace Schlafli.GeometricGramAngular
open EllipticDirectionControl ThreeMovingGeometry ThreePolynomialEnergy SpatialAdjoint
open GeometricFourierPencil FrequencyGain
open scoped ContDiff
noncomputable section

abbrev Matrices := Fin 2 → Fin 3 → Fin 3 → ℝ

/-- The complex Fourier components are the real entries of the actual Gram matrix. -/
def entry (A : Matrices) (d : Direction) (i j : Fin 3) : ℂ :=
  (gram (combined A d) i j : ℝ)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_entry (A : P → Matrices) (d : P → Direction) (n : WithTop ℕ∞)
    (hA : ∀ a i j, ContDiff ℝ n (fun p => A p a i j)) (hd : ContDiff ℝ n d) (i j : Fin 3) :
    ContDiff ℝ n (fun p => entry (A p) (d p) i j) := by
  have hj (a b : Fin 3) : ContDiff ℝ n (fun p => combined (A p) (d p) a b) :=
    (hd.fst.mul (hA 0 a b)).add (hd.snd.mul (hA 1 a b))
  have hg := ThreeSmoothChart.symmetrizer_on (Ω := Set.univ) (fun p => combined (A p) (d p))
    (fun a b => (hj a b).contDiffOn) (basisVector i) (basisVector j)
  exact Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp hg)

attribute [local irreducible] entry

private theorem smooth_partial (F : P → ℝ → ℂ) (h : ContDiff ℝ ∞ F.uncurry) (n : ℕ) :
    ContDiff ℝ ∞ (fun z : P × ℝ => iteratedDeriv n (F z.1) z.2) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    let H (p : P × ℝ) (t : ℝ) := iteratedDeriv n (F p.1) t
    have sh : ContDiff ℝ ∞ H.uncurry := ih.comp (contDiff_fst.fst.prodMk contDiff_snd)
    simp only [iteratedDeriv_succ]
    exact sh.fderiv_apply contDiff_snd contDiff_const (by simp)

/-- A single constant bounds both the value and the angular derivative
on the compact parameter set times the whole closed ball, including zero. -/
private theorem compact_angular (F : P → Direction → ℂ) (h : ContDiff ℝ ∞ F.uncurry)
    (K : Set P) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K, AngularBound (F p) L ∧
      ∀ d ∈ Metric.closedBall (0 : Direction) 1, ‖F p d‖ ≤ L := by
  let H (p : P × Direction) (d : Direction) := F p.1 d
  have sh : ContDiff ℝ ∞ H.uncurry := h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have sd : Continuous (fun p : P × Direction => fderiv ℝ (F p.1) p.2) :=
    Continuous.fderiv sh continuous_snd (by simp)
  have compact := hK.prod (isCompact_closedBall (0 : Direction) 1)
  obtain ⟨C,hC⟩ := compact.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨D,hD⟩ := compact.exists_bound_of_continuousOn sd.continuousOn
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro p hp
  refine ⟨fun d hd => ⟨?_, (hD (p,d) ⟨hp,hd⟩).trans ?_⟩,
    fun d hd => (hC (p,d) ⟨hp,hd⟩).trans ((le_max_left C D).trans (le_max_right _ _))⟩
  · exact (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) d
  · exact (le_max_right C D).trans (le_max_right _ _)

/-- A compact set of arbitrary pairs of real matrices has a common true
Gram-entry bound and angular derivative bound on all sup directions of norm at most one. -/
theorem compact_matrix_bound (K : Set Matrices) (hK : IsCompact K) (i j : Fin 3) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ A ∈ K, AngularBound (fun d => entry A d i j) L ∧
      ∀ d ∈ Metric.closedBall (0 : Direction) 1, ‖entry A d i j‖ ≤ L := by
  apply compact_angular (fun A d => entry A d i j) _ K hK
  apply smooth_entry (fun p : Matrices × Direction => p.1) Prod.snd ∞ _ contDiff_snd
  intro a b c
  exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp
    ((contDiff_apply ℝ _ a).comp contDiff_fst))

/-- Every fixed transverse derivative of the concrete geometric symbol admits
one value and angular derivative bound for a jointly smooth compact family of
matrix curves. Taking n=4 and either coordinate curve gives the two fourth
spatial derivatives used in FrequencyGain. -/
theorem compact_spatial_derivative (A : P → ℝ → Matrices)
    (hA : ∀ a i j, ContDiff ℝ ∞ (fun p : P × ℝ => A p.1 p.2 a i j))
    (K : Set (P × ℝ)) (hK : IsCompact K) (n : ℕ) (i j : Fin 3) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ K,
      AngularBound (fun d => iteratedDeriv n (fun t => entry (A p.1 t) d i j) p.2) L ∧
      ∀ d ∈ Metric.closedBall (0 : Direction) 1,
        ‖iteratedDeriv n (fun t => entry (A p.1 t) d i j) p.2‖ ≤ L := by
  let F (q : P × Direction) (t : ℝ) := entry (A q.1 t) q.2 i j
  have sF : ContDiff ℝ ∞ F.uncurry :=
    smooth_entry (fun p : (P × Direction) × ℝ => A p.1.1 p.2) (fun p => p.1.2) ∞
      (fun a b c => (hA a b c).comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_fst.snd i j
  apply compact_angular
    (fun p d => iteratedDeriv n (fun t => entry (A p.1 t) d i j) p.2) _ K hK
  exact (smooth_partial F sF n).comp
    ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)

abbrev Jets (n : ℕ) := Fin (n+1) → Matrices

/-- Total spatial differentiation of the concrete Gram entry, as a function
of the finite list of pointwise matrix derivatives. -/
def jetEntry (i j : Fin 3) : (n : ℕ) → Jets n → Direction → ℂ
  | 0, U, d => entry (U 0) d i j
  | n+1, U, d => fderiv ℝ (fun V => jetEntry i j n V d)
      (fun s => U s.castSucc) (fun s => U s.succ)

theorem smooth_jet_entry (i j : Fin 3) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Jets n × Direction => jetEntry i j n p.1 p.2) := by
  induction n with
  | zero =>
    apply smooth_entry (fun p : Jets 0 × Direction => p.1 0) Prod.snd ∞ _ contDiff_snd
    intro a b c
    exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp
      ((contDiff_apply ℝ _ (0 : Fin 1)).comp contDiff_fst)))
  | succ n ih =>
    let H (p : Jets (n+1) × Direction) (V : Jets n) := jetEntry i j n V p.2
    have sh : ContDiff ℝ ∞ H.uncurry := ih.comp (contDiff_snd.prodMk contDiff_fst.snd)
    have trunc : ContDiff ℝ ∞ (fun p : Jets (n+1) × Direction => fun s : Fin (n+1) => p.1 s.castSucc) :=
      contDiff_pi.mpr (fun s => (contDiff_apply ℝ _ s.castSucc).comp contDiff_fst)
    have tail : ContDiff ℝ ∞ (fun p : Jets (n+1) × Direction => fun s : Fin (n+1) => p.1 s.succ) :=
      contDiff_pi.mpr (fun s => (contDiff_apply ℝ _ s.succ).comp contDiff_fst)
    exact sh.fderiv_apply trunc tail (by simp)

def derivatives (n : ℕ) (A : ℝ → Matrices) (t : ℝ) : Jets n :=
  fun s => iteratedDeriv s.val A t

theorem jetEntry_eq_derivative (i j : Fin 3) (n : ℕ) (A : ℝ → Matrices)
    (hA : ContDiff ℝ ∞ A) (d : Direction) (t : ℝ) :
    jetEntry i j n (derivatives n A t) d =
      iteratedDeriv n (fun u => entry (A u) d i j) t := by
  induction n generalizing t with
  | zero => simp [jetEntry,derivatives]
  | succ n ih =>
    have eq : iteratedDeriv n (fun u => entry (A u) d i j) =
        (fun u => jetEntry i j n (derivatives n A u) d) := funext (fun u => (ih u).symm)
    rw [iteratedDeriv_succ,eq]
    have ha : HasDerivAt (derivatives n A)
        (fun s => iteratedDeriv (s.val+1) A t) t := by
      apply hasDerivAt_pi.mpr
      intro s
      rw [iteratedDeriv_succ]
      exact (hA.differentiable_iteratedDeriv s.val
        (by exact_mod_cast (WithTop.coe_lt_top s.val : (s.val : ℕ∞) < ⊤)) t).hasDerivAt
    have hj : DifferentiableAt ℝ (fun V : Jets n => jetEntry i j n V d) (derivatives n A t) :=
      ((smooth_jet_entry i j n).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
    exact (hj.hasFDerivAt.comp_hasDerivAt t ha).deriv.symm

/-- One constant works for every smooth matrix curve whose n-jet at the
evaluation point belongs to K, for every direction in the closed ball.
No derivatives of these curves of orders greater than n enter the constant. -/
theorem compact_jet_bound (n : ℕ) (K : Set (Jets n)) (hK : IsCompact K) (i j : Fin 3) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (A : ℝ → Matrices) (t : ℝ), ContDiff ℝ ∞ A → derivatives n A t ∈ K →
      AngularBound (fun d => iteratedDeriv n (fun u => entry (A u) d i j) t) L ∧
      ∀ d ∈ Metric.closedBall (0 : Direction) 1,
        ‖iteratedDeriv n (fun u => entry (A u) d i j) t‖ ≤ L := by
  obtain ⟨L,hL,b⟩ := compact_angular (fun U d => jetEntry i j n U d) (smooth_jet_entry i j n) K hK
  refine ⟨L,hL,?_⟩
  intro A t hA hU
  simpa only [jetEntry_eq_derivative i j n A hA] using b _ hU

/-- Uniform smallness near any reference, simultaneously in the actual
coefficient and its angular derivative, on the full closed direction ball. -/
theorem compact_jet_modulus (n : ℕ) (K : Set (Jets n)) (hK : IsCompact K) (i j : Fin 3)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U ∈ K, ∀ V ∈ K, ‖U-V‖ < δ →
      AngularBound (fun d => jetEntry i j n U d - jetEntry i j n V d) ε ∧
      ∀ d ∈ Metric.closedBall (0 : Direction) 1, ‖jetEntry i j n U d-jetEntry i j n V d‖ < ε := by
  let F := jetEntry i j n
  have h : ContDiff ℝ ∞ F.uncurry := smooth_jet_entry i j n
  let D (p : Jets n × Direction) := fderiv ℝ (F p.1) p.2
  let H (p : Jets n × Direction) (d : Direction) := F p.1 d
  have sh : ContDiff ℝ ∞ H.uncurry := h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have sd : Continuous D := Continuous.fderiv sh continuous_snd (by simp)
  have compact := hK.prod (isCompact_closedBall (0 : Direction) 1)
  have cp := h.continuous.prodMk sd
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cp.continuousOn) ε hε
  refine ⟨δ,hδ,?_⟩
  intro U hU V hV huv
  have control (d : Direction) (hd : d ∈ Metric.closedBall (0 : Direction) 1) :
      dist (F U d) (F V d) < ε ∧ dist (D (U,d)) (D (V,d)) < ε := by
    have pd : dist (U,d) (V,d) < δ := by simpa [Prod.dist_eq, dist_eq_norm] using huv
    exact max_lt_iff.mp (hmod (U,d) ⟨hU,hd⟩ (V,d) ⟨hV,hd⟩ pd)
  have diff (Z : Jets n) (d : Direction) : DifferentiableAt ℝ (F Z) d :=
    (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) d
  refine ⟨?_,fun d hd => by simpa only [dist_eq_norm] using (control d hd).1⟩
  intro d hd
  refine ⟨(diff U d).sub (diff V d),?_⟩
  rw [fderiv_sub (diff U d) (diff V d)]
  simpa only [D,dist_eq_norm] using (control d hd).2.le

#print axioms compact_matrix_bound
#print axioms compact_spatial_derivative
#print axioms compact_jet_bound
#print axioms compact_jet_modulus
end
end Schlafli.GeometricGramAngular
