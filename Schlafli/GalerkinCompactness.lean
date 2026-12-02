import Schlafli.GalerkinLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Schlafli.GalerkinCompactness
open Set Filter Metric BoundedContinuousFunction
open scoped Topology NNReal
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A uniform approximation by a compact set at every tolerance gives a
compact closure. This does not assume a convergent Galerkin subsequence. -/

theorem compact_from_approximants (S : Set X)
    (h : ∀ ε > (0:ℝ), ∃ K : Set X, IsCompact K ∧ ∀ x ∈ S, ∃ y ∈ K, dist x y ≤ ε) :
    IsCompact (closure S) := by
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε he
  obtain ⟨K,hk,ap⟩ := h (ε/2) (half_pos he)
  obtain ⟨T,ht,cov⟩ := Metric.totallyBounded_iff.mp hk.totallyBounded (ε/2) (half_pos he)
  refine ⟨T,ht,fun x hx => ?_⟩
  obtain ⟨y,hy,hyx⟩ := ap x hx
  have cy := cov hy
  simp only [mem_iUnion,mem_ball] at cy ⊢
  obtain ⟨w,hw,hy⟩ := cy
  exact ⟨w,hw,by linarith [dist_triangle x y w]⟩

/-- Uniform high-mode tails and bounded low-mode coefficients give spatial
compactness. The bounds may grow with the retained dimension. -/
theorem compact_from_finite_tails (S : Set X)
    (h : ∀ ε > (0:ℝ), ∃ (m : ℕ) (V : (Fin m → ℝ) →L[ℝ] X) (C : ℝ),
      ∀ x ∈ S, ∃ k : Fin m → ℝ, ‖k‖ ≤ C ∧ dist x (V k) ≤ ε) : IsCompact (closure S) := by
  apply compact_from_approximants S
  intro ε he
  obtain ⟨m,V,C,hp⟩ := h ε he
  refine ⟨V '' closedBall 0 C,(isCompact_closedBall (0:Fin m → ℝ) C).image V.continuous,?_⟩
  intro x hx
  obtain ⟨k,hk,hd⟩ := hp x hx
  exact ⟨V k,⟨k,by simpa [mem_closedBall] using hk,rfl⟩,hd⟩

theorem extract {a b : ℝ} (u : ℕ → ℝ → X) (Q : ℝ≥0)
    (lip : ∀ n, LipschitzOnWith Q (u n) (Icc a b)) (S : Set X) (hs : IsCompact (closure S))
    (rangeS : ∀ n t, t ∈ Icc a b → u n t ∈ S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℝ → X, ContinuousOn v (Icc a b) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => u (φ n) t) atTop (𝓝 (v t)) := by
  let I := Icc a b
  let U (n : ℕ) : I →ᵇ X := .mkOfCompact ⟨fun t => u n t.val,(lip n).to_restrict.continuous⟩
  have eqc : Equicontinuous ((↑) : Set.range U → I → X) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε he
    have hp : 0 < (Q:ℝ)+1 := by positivity
    refine ⟨ε/((Q:ℝ)+1),div_pos he hp,fun x hx p => ?_⟩
    obtain ⟨n,hn⟩ := p.property
    change dist (p.val t) (p.val x) < ε
    rw [← hn]
    have hdist := (lip n).to_restrict.dist_le_mul t x
    change dist (u n t.val) (u n x.val) < ε
    rw [dist_comm x t,lt_div_iff₀ hp] at hx
    exact hdist.trans_lt (by nlinarith [show 0 ≤ dist t x from dist_nonneg])
  have ca : IsCompact (closure (range U)) := BoundedContinuousFunction.arzela_ascoli
    (closure S) hs (range U) (by rintro _ t ⟨n,rfl⟩; exact subset_closure (rangeS n t t.property)) eqc
  obtain ⟨w,_,φ,hmono,conv⟩ := ca.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let v (t : ℝ) := if h : t ∈ I then w ⟨t,h⟩ else 0
  have eq (t : I) : v t.val = w t := by simp [v,t.property]
  refine ⟨φ,hmono,v,continuousOn_iff_continuous_restrict.mpr ?_,fun t ht => ?_⟩
  · exact w.continuous.congr (fun t => (eq t).symm)
  · have co : Continuous (fun g : I →ᵇ X => g (⟨t,ht⟩ : I)) := BoundedContinuousFunction.continuous_eval_const (x:=(⟨t,ht⟩ : I))
    simpa only [eq ⟨t,ht⟩] using (co.tendsto w).comp conv

/-- Galerkin solutions with bounded time speed and uniformly small spatial
tails yield a genuine solution after one subsequence extraction. No candidate
limit, convergence, or solution of the infinite-dimensional IVP is assumed. -/
theorem evolution {a b : ℝ} (hab : a ≤ b) (incl : X →L[ℝ] Y)
    (L : ℝ → X →L[ℝ] Y) (f : ℝ → Y) (J : ℕ → X →L[ℝ] X) (K : ℕ → Y →L[ℝ] Y)
    (uN : ℕ → ℝ → X) (initial : Y) {C D U : ℝ}
    (hJ : ∀ n, ‖J n‖ ≤ C) (hK : ∀ n, ‖K n‖ ≤ D)
    (jlim : ∀ x, Tendsto (fun n => J n x) atTop (𝓝 x))
    (klim : ∀ y, Tendsto (fun n => K n y) atTop (𝓝 y))
    (cL : ContinuousOn L (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (Q : ℝ≥0) (lip : ∀ n, LipschitzOnWith Q (uN n) (Icc a b))
    (unBound : ∀ n t, t ∈ Icc a b → ‖uN n t‖ ≤ U)
    (tails : ∀ ε > (0:ℝ), ∃ (m : ℕ) (V : (Fin m → ℝ) →L[ℝ] X) (H : ℝ),
      ∀ n t, t ∈ Icc a b → ∃ k : Fin m → ℝ, ‖k‖ ≤ H ∧ dist (uN n t) (V k) ≤ ε)
    (ia : ∀ n, incl (uN n a) = initial)
    (ode : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (fun s => incl (uN n s))
      (K n (L t (J n (uN n t))+f t)) (Icc a b) t) :
    ∃ u : ℝ → X, ContinuousOn u (Icc a b) ∧ incl (u a) = initial ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => incl (u s)) (L t (u t)+f t) (Icc a b) t := by
  let S : Set X := {x | ∃ n t, t ∈ Icc a b ∧ uN n t = x}
  have compact : IsCompact (closure S) := by
    apply compact_from_finite_tails S
    intro ε he
    obtain ⟨m,V,H,near⟩ := tails ε he
    exact ⟨m,V,H,by rintro x ⟨n,t,ht,rfl⟩; exact near n t ht⟩
  obtain ⟨φ,mono,u,cu,pt⟩ := extract uN Q lip S compact (fun n t ht => ⟨n,t,ht,rfl⟩)
  have solved := GalerkinLimit.solve_from_cutoffs hab incl L f (J ∘ φ) (K ∘ φ) (uN ∘ φ) u initial
    (fun n => hJ _) (fun n => hK _) (fun x => (jlim x).comp mono.tendsto_atTop)
    (fun y => (klim y).comp mono.tendsto_atTop) cL cf (fun n => (lip _).continuousOn)
    cu (fun n => unBound _) pt (fun n => ia _) (fun n => ode _)
  exact ⟨u,cu,solved.1,solved.2.2⟩

#print axioms compact_from_finite_tails
#print axioms evolution
end
end Schlafli.GalerkinCompactness


