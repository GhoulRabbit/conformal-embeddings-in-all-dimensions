import Conformal49.LocalFlow

/-! Smooth parameter families for a nonautonomous ODE on a common two-sided strip. -/
namespace Conformal49.ParameterODE
open Set Filter
open scoped Topology ContDiff
noncomputable section

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable [ProperSpace P] [CompleteSpace P]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [ProperSpace V] [CompleteSpace V]

/-- The parameter stays fixed and the internal clock advances at unit speed.
All initial values in the inner neighborhood share the same existence interval. -/
theorem local_solution {U : Set (ℝ × P)} (uo : IsOpen U) {p₀ : P} (center : ((0:ℝ),p₀) ∈ U)
    {A : (ℝ × P) × V → V} (smooth : ContDiffOn ℝ ∞ A (U ×ˢ univ))
    {f : P → V} (initial : ContDiff ℝ ∞ f) :
    ∃ (T : ℝ) (B : Set P) (u : ℝ × P → V), 0 < T ∧ IsOpen B ∧ p₀ ∈ B ∧
      Ioo (-T) T ×ˢ B ⊆ U ∧ ContDiffOn ℝ ∞ u (Ioo (-T) T ×ˢ B) ∧
      (∀ p ∈ B, u (0,p) = f p) ∧
      ∀ t ∈ Ioo (-T) T, ∀ p ∈ B, HasDerivAt (fun s => u (s,p)) (A ((t,p),u (t,p))) t := by
  let W (q : (ℝ × P) × V) := (((1:ℝ),(0:P)),A q)
  have sw : ContDiffOn ℝ ∞ W (U ×ˢ univ) := contDiffOn_const.prodMk smooth
  obtain ⟨O,H,oo,h₀,hH,at0,flow⟩ := LocalFlow.flow_on_open (uo.prod isOpen_univ) sw
    (show (((0:ℝ),p₀),f p₀) ∈ U ×ˢ univ from ⟨center,trivial⟩)
  let start (p : P) := (((0:ℝ),p),f p)
  let lift (z : ℝ × P) := (z.1,start z.2)
  have ss : ContDiff ℝ ∞ start := (contDiff_const.prodMk contDiff_id).prodMk initial
  have sl : ContDiff ℝ ∞ lift := contDiff_fst.prodMk (ss.comp contDiff_snd)
  have near : U ∩ lift ⁻¹' O ∈ 𝓝 ((0:ℝ),p₀) :=
    inter_mem (uo.mem_nhds center) (sl.continuous.continuousAt.tendsto (oo.mem_nhds h₀))
  obtain ⟨J,B,jo,zJ,bo,inB,rect⟩ := mem_nhds_prod_iff'.mp near
  obtain ⟨T,hT,ball⟩ := Metric.mem_nhds_iff.mp (jo.mem_nhds zJ)
  have strip : Ioo (-T) T ×ˢ B ⊆ U ∩ lift ⁻¹' O := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    apply rect
    exact ⟨ball (Metric.mem_ball.mpr (by rw [Real.dist_eq,sub_zero]; exact abs_lt.mpr ht)),hp⟩
  have sH : ContDiffOn ℝ ∞ (H ∘ lift) (Ioo (-T) T ×ˢ B) :=
    hH.comp sl.contDiffOn (fun _ h => (strip h).2)
  let u (z : ℝ × P) := (H (lift z)).2
  have zero : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have origin (p : P) (hp : p ∈ B) : H (lift (0,p)) = start p :=
    at0 (start p) (strip (show ((0:ℝ),p) ∈ Ioo (-T) T ×ˢ B from ⟨zero,hp⟩)).2
  refine ⟨T,B,u,hT,bo,inB,fun _ h => (strip h).1,contDiff_snd.comp_contDiffOn sH,
    fun p hp => congrArg Prod.snd (origin p hp),?_⟩
  intro t ht p hp
  have d (s : ℝ) (hs : s ∈ Ioo (-T) T) := (flow (lift (s,p))
    (strip (show (s,p) ∈ Ioo (-T) T ×ˢ B from ⟨hs,hp⟩)).2).2.2
  let err (s : ℝ) := (H (lift (s,p))).1 - (s,p)
  have errD (s : ℝ) (hs : s ∈ Ioo (-T) T) : HasDerivAt err 0 s := by
    have path : HasDerivAt (fun r : ℝ => (r,p)) ((1:ℝ),(0:P)) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s p)
    have coord : HasDerivAt (fun r => (H (lift (r,p))).1) ((1:ℝ),(0:P)) s :=
      (ContinuousLinearMap.fst ℝ (ℝ × P) V).hasFDerivAt.comp_hasDerivAt s (d s hs)
    exact (coord.sub path).congr_deriv (sub_self _)
  have equal := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (errD s hs).differentiableAt.differentiableWithinAt) (fun s hs => (errD s hs).deriv) ht zero
  have e0 : err 0 = 0 := by dsimp only [err]; rw [origin p hp]; exact sub_self _
  have pos := sub_eq_zero.mp (equal.trans e0)
  have du : HasDerivAt (fun s => u (s,p)) (A (H (lift (t,p)))) t :=
    (ContinuousLinearMap.snd ℝ (ℝ × P) V).hasFDerivAt.comp_hasDerivAt t (d t ht)
  have at_t : H (lift (t,p)) = ((t,p),u (t,p)) := Prod.ext pos rfl
  rwa [at_t] at du

end
end Conformal49.ParameterODE
