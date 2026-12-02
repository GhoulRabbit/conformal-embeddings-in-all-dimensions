import Conformal49.CharacteristicReduction

/-! Smooth gauges across the characteristic variety of every nearby geometric background. -/
namespace Conformal49.CharacteristicCharts

open Matrix Set Filter Schlafli Schlafli.FourSymbolStability
open FourDimReconstruction (E W principalCoefficient)
open ReferenceOperator (inChart splitChart)
open ReferenceNeighborhood (jet)
open ReferenceFourOriginal (Reference)
open CharacteristicReduction
open scoped Topology

noncomputable section
set_option maxHeartbeats 1200000
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {k : WithTop ℕ∞} {Ω : Set D}

theorem pencil_entries {A : D → Coeff} {ξ : D → X} (hA : ContDiffOn ℝ k A Ω)
    (hξ : ContDiffOn ℝ k ξ Ω) (i j : I) :
    ContDiffOn ℝ k (fun x => pencil (A x) (ξ x) i j) Ω := by
  apply ContDiffOn.sum
  intro l _
  exact (contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j) l).mul
    (contDiffOn_pi.mp hξ l)

private theorem gauge_entries {A : D → Mat} (ha : ∀ u v, ContDiffOn ℝ k (fun x => A x u v) Ω)
    (i j u v : I) : ContDiffOn ℝ k (fun x => gauge (A x) i j u v) Ω := by
  by_cases e : u = j
  · subst u; simp only [gauge,Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [gauge,Matrix.updateRow_ne e]; exact ha _ _

theorem cofactor_smooth {A : D → Mat} (ha : ∀ u v, ContDiffOn ℝ k (fun x => A x u v) Ω)
    (i j : I) : ContDiffOn ℝ k (fun x => (A x).adjugate i j) Ω := by
  simp_rw [← gauge_det]
  exact PivotRegularity.determinant_on _ (gauge_entries ha i j)

theorem correct_smooth {A : D → Mat} (ha : ∀ u v, ContDiffOn ℝ k (fun x => A x u v) Ω)
    {i j : I} (h : ∀ x ∈ Ω, (A x).adjugate i j ≠ 0) {y : D → X}
    (hy : ContDiffOn ℝ k y Ω) : ContDiffOn ℝ k (fun x => correct (A x) i j (y x)) Ω := by
  apply contDiffOn_pi.mpr
  intro u
  change ContDiffOn ℝ k (fun x => ∑ l : I, (gauge (A x) i j)⁻¹ u l * y x l) Ω
  apply ContDiffOn.sum
  intro l _
  exact (PivotRegularity.inverse_entry_on _ (gauge_entries ha i j)
    (fun x hx => (gauge_det (A x) i j).trans_ne (h x hx)) u l).mul (contDiffOn_pi.mp hy l)

theorem polarizations_smooth {A : D → Mat} (ha : ∀ u v, ContDiffOn ℝ k (fun x => A x u v) Ω)
    {i j : I} (h : ∀ x ∈ Ω, (A x).adjugate i j ≠ 0) :
    ContDiffOn ℝ k (fun x => right (A x) i j) Ω ∧ ContDiffOn ℝ k (fun x => left (A x) i) Ω :=
  ⟨correct_smooth ha h (contDiffOn_const (c := (Pi.single j 1 : X))),
    contDiffOn_pi.mpr fun l => cofactor_smooth ha i l⟩

private theorem cofactor_cont (i j : I) :
    Continuous (fun p : Coeff × X => (pencil p.1 p.2).adjugate i j) := by
  let A : Coeff × X → Mat := fun p => pencil p.1 p.2
  have ha (u v : I) : ContDiffOn ℝ 1 (fun p => A p u v) Set.univ :=
    pencil_entries contDiff_fst.contDiffOn contDiff_snd.contDiffOn u v
  exact (contDiffOn_univ.mp (cofactor_smooth ha i j)).continuous

private theorem product_bound {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (c : Y × Z → ℝ) (hc : Continuous c) (b : Y) (ξ : Z) (hnz : c (b,ξ) ≠ 0) :
    ∃ (V : Set Y) (U : Set Z) (δ : ℝ), V ∈ 𝓝 b ∧ IsOpen U ∧ ξ ∈ U ∧
      0 < δ ∧ ∀ b' ∈ V, ∀ η ∈ U, δ < |c (b',η)| := by
  have hp := abs_pos.mpr hnz
  have neighborhood : {z | |c (b,ξ)|/2 < |c z|} ∈ 𝓝 (b,ξ) :=
    (isOpen_lt continuous_const hc.abs).mem_nhds (half_lt_self hp)
  obtain ⟨V,U,hV,bV,hU,ξU,good⟩ := mem_nhds_prod_iff'.mp neighborhood
  exact ⟨V,U,_,hV.mem_nhds bV,hU,ξU,half_pos hp,fun b' h₁ η h₂ => @good (b',η) ⟨h₁,h₂⟩⟩

private theorem chart_at (b : Coeff) (ξ : X) (reg : gradient (b,ξ) ≠ 0) :
    ∃ (i j : I) (V : Set Coeff) (U : Set X) (δ : ℝ), V ∈ 𝓝 b ∧ IsOpen U ∧ ξ ∈ U ∧
      0 < δ ∧ ∀ b' ∈ V, ∀ η ∈ U, δ < |(pencil b' η).adjugate i j| := by
  obtain ⟨i,j,hnz⟩ := exists_cofactor reg
  exact ⟨i,j,product_bound (fun z : Coeff × X => (pencil z.1 z.2).adjugate i j)
    (cofactor_cont i j) b ξ hnz⟩

/-- Pick the same row and column throughout a frequency neighborhood, a fixed
spatial ball, and every background in a prescribed two-jet neighborhood.
The strict cofactor bound also holds off the characteristic variety. -/
theorem geometric_chart {O F a} (h : Reference O F a) {ξ : X} (hn : ξ ≠ 0) :
    ∃ (i j : I) (U : Set X) (r ε δ : ℝ), IsOpen U ∧ ξ ∈ U ∧ 0 < r ∧ 0 < ε ∧ 0 < δ ∧
      Metric.ball (0:E) r ⊆ splitChart ⁻¹' O ∧
      ∀ (G : E → W) (x : E), x ∈ Metric.ball (0:E) r → dist (jet G x) (jet (inChart F) x) < ε →
        ∀ η ∈ U, δ < |(pencil (principalCoefficient G x) η).adjugate i j| := by
  let b := principalCoefficient (inChart F) 0
  obtain ⟨d,hd,detEq⟩ := ReferenceOperator.reference_determinant h
  have reg : gradient (b,ξ) ≠ 0 := regular_of_equivalent_determinant b
    (frequencyEquiv FourDimSeed.frame FourDimSeed.frame_det_ne).symm hd detEq hn
  obtain ⟨i,j,V,U,δ,hV,hU,ξU,hδ,good⟩ := chart_at b ξ reg
  obtain ⟨r,ε,hr,he,dom,near⟩ := ReferenceNeighborhood.coefficients_on_fixed_ball h hV
  exact ⟨i,j,U,r,ε,δ,hU,ξU,hr,he,hδ,dom,
    fun G x hx close η hy => good _ (near G x hx close) η hy⟩

end
end Conformal49.CharacteristicCharts
