import Schlafli.NewtonGuardedRecurrence
import Schlafli.NewtonGuardedOrbitHigh
import Schlafli.ChosenGuardedRawLow

namespace Schlafli
open NewtonGuardedOrbitFamily
noncomputable section

/-- Every smooth positive definite three-dimensional metric admits, near
every point, a smooth conformal embedding into Euclidean five-space. -/
theorem verified_local_conformal35 : LocalConformal35 := by
  obtain ⟨η₁,h₁,low⟩ := ChosenGuardedRawLow.index_low
  obtain ⟨η₂,h₂,high⟩ := raw_high
  let extra : ℝ := min 1 (min η₁ η₂)
  have h : 0<extra := lt_min zero_lt_one (lt_min h₁ h₂)
  obtain ⟨ρ,M,G,H,hr,lim,hM,_,_,assemble⟩ := NewtonGuardedOrbitFamily.assemble h
  have l₁ : ρ≤η₁ := (lim.trans (min_le_right _ _)).trans (min_le_left _ _)
  have l₂ : ρ≤η₂ := (lim.trans (min_le_right _ _)).trans (min_le_right _ _)
  have l : ρ≤1 := lim.trans (min_le_left _ _)
  apply ChosenMetricTerminal.conformal_of_uniform_at 6 (by decide)
  intro Ω g op _ hg pd _ F
  have symm (x) (hx : x∈Ω) (i j : Fin 3) : g x i j=g x j i := by
    simpa using ((pd x hx).isHermitian.apply j i)
  have st := assemble op hg symm F
  obtain ⟨B,hB,bd⟩ := low M G H hM
  exact ⟨ρ,M,G,H,hr,NewtonGuardedRecurrence.terminal hr.le l hg st.issued 9
    (high l₂ hM st) B hB (fun i => bd F l₁ i (st.smooth i) (st.issued i))⟩

#print axioms verified_local_conformal35
end
end Schlafli
