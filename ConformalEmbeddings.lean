import ConformalEmbeddings.AuditThree
import ConformalEmbeddings.AuditFour
import ConformalEmbeddings.TargetDimension

/-! Sharp smooth local conformal embedding dimensions for sources of dimensions three and four. -/
namespace ConformalEmbeddings

/-- The least Euclidean dimension admitting local smooth conformal embeddings
of every smooth positive definite metric of source dimension `n`. -/
abbrev IsOptimalDimension (n N : ℕ) : Prop :=
  IsLeast {m : ℕ | Schlafli.LocalMetricTarget n m (fun a => 0 < a)} N

/-- Five is the least universal target dimension for a smooth three-metric. -/
theorem optimal_dimension_three : IsOptimalDimension 3 5 := by
  refine ⟨Schlafli.verified_local_conformal35, ?_⟩
  intro N hN
  by_contra! hlt
  exact Schlafli.verified_not_local_conformal34 (target_mono (by omega : N ≤ 4) hN)

/-- Nine is the least universal target dimension for a smooth four-metric. -/
theorem optimal_dimension_four : IsOptimalDimension 4 9 :=
  Conformal49.optimal_dimension

theorem sharp_dimensions : IsOptimalDimension 3 5 ∧ IsOptimalDimension 4 9 :=
  ⟨optimal_dimension_three, optimal_dimension_four⟩

/-- In both source dimensions the sharp target is one less than the number
of independent coefficients of the metric. -/
theorem optimal_dimension {n : ℕ} (hn : n = 3 ∨ n = 4) :
    IsOptimalDimension n (n * (n + 1) / 2 - 1) := by
  rcases hn with rfl | rfl
  · exact optimal_dimension_three
  · exact optimal_dimension_four

#print axioms sharp_dimensions

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ConformalEmbeddings.optimal_dimension_three,
                ``ConformalEmbeddings.optimal_dimension_four,
                ``ConformalEmbeddings.sharp_dimensions,
                ``ConformalEmbeddings.optimal_dimension] do
    let dependencies ← Lean.collectAxioms decl
    for dep in dependencies do
      unless allowed.contains dep do
        throwError "Unexpected axiom of {decl}: {dep}"
    Lean.logInfo m!"{decl}: {dependencies}"

end ConformalEmbeddings
