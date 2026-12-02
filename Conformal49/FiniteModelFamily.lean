import Conformal49.FiniteJetTuples
import Conformal49.FiniteJetProducts
import Conformal49.GuardedJets

/-! A smooth finite-dimensional model on a fixed compact parameter set
takes bounded finite jets of any coefficient map to uniform output jets. -/
namespace Conformal49.FiniteModelFamily
open Set Filter Metric PhysicalJetBounds
open scoped Topology ContDiff
noncomputable section
variable {X J Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
variable [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [ProperSpace X] in
theorem compact_jets (V : Set X) (vo : IsOpen V) (f : X → Z) (sf : ContDiffOn ℝ ∞ f V)
    (S : Set X) (cs : IsCompact S) (sub : S ⊆ V) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ S, ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ A := by
  have each (k : ℕ) : ∃ C : ℝ, ∀ p ∈ S, ‖iteratedFDeriv ℝ k f p‖ ≤ C := by
    have c := sf.continuousOn_iteratedFDerivWithin (m := k) (WithTop.coe_le_coe.mpr le_top) vo.uniqueDiffOn
    have cc : ContinuousOn (iteratedFDeriv ℝ k f) V :=
      c.congr (fun x hx => (iteratedFDerivWithin_of_isOpen k vo hx).symm)
    exact cs.exists_bound_of_continuousOn (cc.mono sub)
  choose C cap using each
  let A := ∑ i ∈ Finset.range (n+1), max 0 (C i)
  refine ⟨A,Finset.sum_nonneg (fun i _ => le_max_left ..),?_⟩
  intro x hx k hk
  exact (cap k x hx).trans ((le_max_right ..).trans (Finset.single_le_sum (f := fun i => max 0 (C i))
    (fun i _ => le_max_left ..) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))

theorem bounded_guarded (V : Set (J × X)) (vo : IsOpen V) (f : J × X → Z) (sf : ContDiffOn ℝ ∞ f V)
    (S : Set J) (cs : IsCompact S) (D : ℝ) (sub : S ×ˢ closedBall (0:X) D ⊆ V)
    (d n : ℕ) (M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ P ≥ 1, ∀ (U : Set X), IsOpen U → ∀ g : X → J, ContDiffOn ℝ ∞ g U → (∀ x ∈ U, g x ∈ S) →
      GuardedJets.On U g d n P M →
      GuardedJets.On (U ×ˢ ball (0:X) D) (fun p => f (g p.1,p.2)) d n P C := by
  obtain ⟨A,an,outer⟩ := compact_jets V vo f sf _ (cs.prod (isCompact_closedBall (0:X) D)) sub n
  let fst := ContinuousLinearMap.fst ℝ X X
  let snd := ContinuousLinearMap.snd ℝ X X
  let Q := max ‖snd‖ D
  let B := max M Q
  have bn : 0 ≤ B := mn.trans (le_max_left ..)
  let H := GuardedComposition.constant (fun _ => A) (fun _ => B)
  have hn : ∀ k, 0 ≤ H k := GuardedComposition.constant_nonneg (fun _ => an) (fun _ => bn)
  let C := ∑ k ∈ Finset.range (n+1), H k
  refine ⟨C,Finset.sum_nonneg (fun j _ => hn j),?_⟩
  intro P p1 U uo g sg ins jg
  let W := U ×ˢ ball (0:X) D
  let lift (z : X × X) := (g z.1,z.2)
  have wo : IsOpen W := uo.prod isOpen_ball
  have s₁ : ContDiffOn ℝ ∞ (g ∘ fst) W := sg.comp fst.contDiff.contDiffOn (fun _ hz => hz.1)
  have j₂ : JetsOn W snd n Q := FiniteJetProducts.linear snd n (le_max_left ..)
    (fun _ h => (mem_ball_zero_iff.mp h.2).le.trans (le_max_right ..))
  have sp : ContDiffOn ℝ ∞ lift W := s₁.prodMk snd.contDiff.contDiffOn
  have inside (x : X × X) (hx : x ∈ W) : lift x ∈ S ×ˢ closedBall (0:X) D := ⟨ins _ hx.1,ball_subset_closedBall hx.2⟩
  have data (k : ℕ) (hk : k ≤ n) (x : X × X) (hx : x ∈ W) : ‖iteratedFDeriv ℝ k lift x‖ ≤ B*P^(k-d) := by
    have ge : 1 ≤ P^(k-d) := one_le_pow₀ p1
    have nn : 0 ≤ B*P^(k-d) := mul_nonneg bn (zero_le_one.trans ge)
    have first : JetsOn W (g ∘ fst) k (B*P^(k-d)) := by
      intro j hj z hz
      exact (InverseJetBounds.pull_nonexpansive uo sg fst (fun q => norm_fst_le q) j (x := z) hz.1).trans
        (((GuardedJets.plain jg p1 mn hk) j hj _ hz.1).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans ge)))
    have second : JetsOn W snd k (B*P^(k-d)) := fun j hj z hz =>
      (j₂ j (hj.trans hk) z hz).trans ((le_max_right M Q).trans (le_mul_of_one_le_right bn ge))
    have pair := FiniteJetTuples.pair wo s₁ snd.contDiff.contDiffOn k nn first second
    simpa only [max_self] using pair k le_rfl x hx
  intro k hk x hx
  have got := GuardedComposition.at_fixed_outer (sf.contDiffAt (vo.mem_nhds (sub (inside x hx))))
    (sp.contDiffAt (wo.mem_nhds hx)) k d p1 (fun _ => an) (fun _ => bn)
    (fun j hj => outer _ (inside x hx) j (hj.trans hk)) (fun j hj => data j (hj.trans hk) x hx)
  exact got.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := H) (fun j _ => hn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (pow_nonneg (zero_le_one.trans p1) _))

theorem bounded (V : Set (J × X)) (vo : IsOpen V) (f : J × X → Z) (sf : ContDiffOn ℝ ∞ f V)
    (S : Set J) (cs : IsCompact S) (D : ℝ) (sub : S ×ˢ closedBall (0:X) D ⊆ V)
    (n : ℕ) (M : ℝ) (mn : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (U : Set X), IsOpen U → ∀ g : X → J, ContDiffOn ℝ ∞ g U → (∀ x ∈ U, g x ∈ S) →
      JetsOn U g n M → JetsOn (U ×ˢ ball (0:X) D) (fun p => f (g p.1,p.2)) n C := by
  obtain ⟨C,cn,run⟩ := bounded_guarded V vo f sf S cs D sub 0 n M mn
  exact ⟨C,cn,fun U uo g sg inside jets => GuardedJets.one.mp (run 1 le_rfl U uo g sg inside (GuardedJets.one.mpr jets))⟩

end
end Conformal49.FiniteModelFamily
