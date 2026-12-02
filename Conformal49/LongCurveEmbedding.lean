import Conformal49.LongCurve
import Schlafli.FourConformalLocal

namespace Conformal49.LongCurve
noncomputable section
open Filter Set
open scoped ContDiff Topology

/-- Embedded form of the one-dimensional basis of Long's induction. All
the metric and jet assertions concern the same analytic map. -/
theorem embedded_curve {m : ℕ} (g : ℝ → ℝ) (B : Fin m → ℝ) (hg : AnalyticAt ℝ g 0)
    (g0 : g 0 = 1) (g1 : HasDerivAt g 0 0) :
    ∃ (U : Set ℝ) (F : ℝ → V m), IsOpen U ∧ 0 ∈ U ∧ AnalyticOnNhd ℝ F U ∧
      Topology.IsEmbedding (fun t : U => F t.val) ∧ F 0 = 0 ∧
      HasDerivAt F (1,0) 0 ∧ HasDerivAt (deriv F) (0,B) 0 ∧
      ∀ t ∈ U, speedSq (deriv F t) = g t := by
  obtain ⟨F,ha,F0,dF,d2F,eqn⟩ := prescribed_curve g B hg g0 g1
  obtain ⟨S,hS,os,s0⟩ := mem_nhds_iff.mp (ha.eventually_analyticAt.and eqn)
  have hs : ContDiffOn ℝ Schlafli.CoordinateTransfer.smoothOrder F S := by
    intro x hx
    exact (hS hx).1.contDiffAt.contDiffWithinAt
  have inj : Function.Injective (fderiv ℝ F 0) := by
    rw [dF.hasFDerivAt.fderiv]
    intro x y h
    simpa using congrArg Prod.fst h
  obtain ⟨U,sub,hop,z,emb⟩ := Schlafli.FourConformalLocal.embedding_near os s0 hs inj
  exact ⟨U,F,hop,z,fun _ hx => (hS (sub hx)).1,emb,F0,dF,d2F,fun _ hx => (hS (sub hx)).2⟩

end
end Conformal49.LongCurve
