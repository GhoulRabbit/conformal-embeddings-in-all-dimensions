import Schlafli.FullCutoffBound
import Schlafli.PrincipalProduction

namespace Schlafli.PrincipalRateBound
open FourierCoupling PrincipalProduction FiniteHilbertEnergy FilteredEnergyPair
open FilteredGenerator FilteredEvolution FourierSchur Filter
open scoped InnerProductSpace Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def P (A : Channel → Op E) (m k : FourierCoupling.Freq) : Op E := ∑ j, lCell A j m k

private def term (W : Finset FourierCoupling.Freq) (σ : FourierCoupling.Freq → ℝ)
    (A : Channel → Op E) (H : FourierCoupling.Freq → FourierCoupling.Freq → Op E)
    (u : FourierCoupling.Freq → E) (m n : FourierCoupling.Freq) : E :=
  ((σ n-σ m:ℝ):ℂ) • (qCell H m n) (perform W (P A) (filterMode σ u) n)

omit [CompleteSpace E] in
private theorem fold_directions (W : Finset FourierCoupling.Freq) (σ : FourierCoupling.Freq → ℝ)
    (A : Channel → Op E) (H : FourierCoupling.Freq → FourierCoupling.Freq → Op E)
    (u : FourierCoupling.Freq → E) (n : FourierCoupling.Freq) :
    ∑ j : Fin 2, GalerkinCoercivity.quadratic W u (applyK W (leftDefect σ A H (j,n)) u) =
      ∑ m ∈ W, (⟪u m, term W σ A H u m n⟫_ℂ).re := by
  have cell (m : FourierCoupling.Freq) :
      ∑ j : Fin 2, applyK W (leftDefect σ A H (j,n)) u m = term W σ A H u m n := by
    simp only [applyK, leftDefect, FullComposition.leftCell, term, perform, P, filterMode,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul, RCLike.real_smul_eq_coe_smul (K:=ℂ),
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact Complex.ofReal_mul _ _
  simp only [GalerkinCoercivity.quadratic, ← cell, inner_sum, Complex.re_sum]
  rw [Finset.sum_comm]

private theorem cofinal :
    Tendsto (fun T : Finset FourierCoupling.Freq => (Finset.univ : Finset (Fin 2)) ×ˢ T) atTop atTop := by
  apply tendsto_atTop.2
  intro F
  filter_upwards [eventually_ge_atTop (F.image Prod.snd)] with T hT
  intro c hc
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hT (Finset.mem_image_of_mem _ hc)⟩

omit [InnerProductSpace ℂ E] [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem mass_nonneg (W : Finset FourierCoupling.Freq) (u : FourierCoupling.Freq → E) :
    0 ≤ GalerkinCoercivity.mass W u := Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem pair_le (W : Finset FourierCoupling.Freq) (u g : FourierCoupling.Freq → E)
    {D : ℝ} (hd : 0 ≤ D) (bd : GalerkinCoercivity.mass W g ≤ D^2*GalerkinCoercivity.mass W u) :
    GalerkinCoercivity.quadratic W u g ≤ D*GalerkinCoercivity.mass W u := by
  let T := ∑ m ∈ W, ‖u m‖*‖g m‖
  have q : GalerkinCoercivity.quadratic W u g ≤ T := Finset.sum_le_sum fun m _ =>
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm _ _)
  have cs : T^2 ≤ GalerkinCoercivity.mass W u * GalerkinCoercivity.mass W g :=
    Finset.sum_mul_sq_le_sq_mul_sq W _ _
  have hb := cs.trans (mul_le_mul_of_nonneg_left bd (mass_nonneg W u))
  apply q.trans
  apply le_of_sq_le_sq _ (mul_nonneg hd (mass_nonneg W u))
  nlinarith only [hb]

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem contraction (W : Finset FourierCoupling.Freq) (u : FourierCoupling.Freq → E)
    (σ : FourierCoupling.Freq → ℝ) (rng : ∀ k, σ k ∈ Set.Icc (0:ℝ) 1) :
    GalerkinCoercivity.mass W (filterMode σ u) ≤ GalerkinCoercivity.mass W u := by
  apply Finset.sum_le_sum
  intro k _
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [filterMode,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rng k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (rng k).2

private theorem each_defect (W : Finset FourierCoupling.Freq)
    (A : Channel → Op E) (G : FourierCoupling.Freq → FourierCoupling.Freq → Op E)
    (u : FourierCoupling.Freq → E) {C a N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hn : 1 ≤ N)
    (dg : ∀ m ∈ W, ∀ n, ‖qCell G m n‖ ≤ C*latticeWeight 4 (m-n))
    (dp : ∀ m, ∀ k ∈ W, ‖P A m k‖ ≤ a*CutoffCommutator.weight k*latticeWeight 4 (m-k)) :
    let σ := fun k => profile (N⁻¹ • CutoffCommutator.coord k)
    let R := ∑' d, latticeWeight 3 d
    ∃ x : ℝ, HasSum (fun n => ∑ j : Fin 2,
      GalerkinCoercivity.quadratic W u (applyK W (leftDefect σ A G (j,n)) u)) x ∧
      x ≤ (4*C*R)*(a*R)*GalerkinCoercivity.mass W u := by
  intro σ R
  have hR : 0 ≤ R := tsum_nonneg (latticeWeight_nonneg 3)
  obtain ⟨sm,bd⟩ := FullCutoffBound.full_after_generator W W (P A) (qCell G)
    (filterMode σ u) hc ha hn dg dp
  let f (m : FourierCoupling.Freq) := ∑' n, term W σ A G u m n
  have lim (m) (hm : m ∈ W) : HasSum (fun n => (⟪u m, term W σ A G u m n⟫_ℂ).re)
      (⟪u m, f m⟫_ℂ).re := by
    let F : E →+ ℝ := {
      toFun := fun v => (⟪u m, v⟫_ℂ).re
      map_zero' := by simp
      map_add' := by intro x y; simp [inner_add_right] }
    exact (sm m hm).hasSum.map F (Complex.continuous_re.comp (continuous_const.inner continuous_id))
  refine ⟨GalerkinCoercivity.quadratic W u f, ?_, ?_⟩
  · rw [funext (fold_directions W σ A G u)]
    exact hasSum_sum (s:=W) lim
  · apply pair_le _ _ _ (mul_nonneg (mul_nonneg (by positivity) hR) (mul_nonneg ha hR))
    have hv := contraction W u σ (fun k => profile_range _)
    calc GalerkinCoercivity.mass W f ≤ (4*C*R)^2*((a*R)^2*GalerkinCoercivity.mass W (filterMode σ u)) := bd
         _ ≤ (4*C*R)^2*((a*R)^2*GalerkinCoercivity.mass W u) := by gcongr
         _ = _ := by ring

theorem uniform_principal (W : Finset FourierCoupling.Freq) (A : Channel → Op E)
    (H : FourierCoupling.Freq → FourierCoupling.Freq → Op E) (u : FourierCoupling.Freq → E)
    {v : FourierCoupling.Freq → ℝ} (hv : Bounds H v) (vs : Summable v) (asum : Summable (FourierCoupling.mass A))
    (cancel : ∀ m ∈ W, ∀ k ∈ W, HasSum (fun c => principal A H c m k) 0)
    {C a N : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ a) (hn : 1 ≤ N)
    (dh : ∀ d k, ‖H d k‖ ≤ C*latticeWeight 4 d)
    (dp : ∀ m, ∀ k ∈ W, ‖P A m k‖ ≤ a*CutoffCommutator.weight k*latticeWeight 4 (m-k))
    (out : ∀ n ∉ W, profile (N⁻¹ • CutoffCommutator.coord n) = 0) :
    let σ := fun k => profile (N⁻¹ • CutoffCommutator.coord k)
    let R := ∑' d, latticeWeight 3 d
    spatialRate W (hermitianPart (qCell H)) u (applyK W (generator σ A) u) ≤
      ((∑' c, FourierCoupling.mass A c)*(∑' d, v d) + 2*(4*C*R)*(a*R))*GalerkinCoercivity.mass W u := by
  intro σ R
  have adjdec (m : FourierCoupling.Freq) (_ : m ∈ W) (n : FourierCoupling.Freq) :
      ‖qCell (adjSymbol H) m n‖ ≤ C*latticeWeight 4 (m-n) := by
    rw [adj_symbol_cell, dagger, LinearIsometryEquiv.norm_map]
    have even (d : FourierCoupling.Freq) : latticeWeight 4 (-d) = latticeWeight 4 d := by
      simp [latticeWeight]
    simpa only [qCell, ← neg_sub m n, even] using dh (n-m) m
  obtain ⟨x,hx,bx⟩ := each_defect W A H u hc ha hn (fun m _ n => dh (m-n) n) dp
  obtain ⟨y,hy,by'⟩ := each_defect W A (adjSymbol H) u hc ha hn adjdec dp
  let G := GalerkinCoercivity.quadratic W u (applyK W (fun m k => ∑' c, FullComposition.commutators σ A H m k c) u)
  have paired := (all_defect_forms W σ out A H u hv vs asum).comp cofinal
  have regroup : HasSum (fun n => (∑ j : Fin 2, GalerkinCoercivity.quadratic W u
      (applyK W (leftDefect σ A H (j,n)) u)) + (∑ j : Fin 2, GalerkinCoercivity.quadratic W u
      (applyK W (leftDefect σ A (adjSymbol H) (j,n)) u))) G := by
    apply paired.congr'
    filter_upwards with T
    dsimp [Function.comp_def]
    rw [Finset.sum_product,Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
  have eg := regroup.unique (hx.add hy)
  let L := (∑' c, FourierCoupling.mass A c)*(∑' d, v d)
  have hL : 0 ≤ L := mul_nonneg (tsum_nonneg (fun c => by unfold FourierCoupling.mass size; positivity))
    (tsum_nonneg (fun d => (norm_nonneg (H d 0)).trans (hv.value d 0)))
  let z := filterMode σ u
  have main := pair_le W z (applyK W (fullKernel A H) z) hL (infinite_coupled_l2 A H hv vs asum W W cancel z)
  have contract := contraction W u σ (fun k => profile_range _)
  have twist : GalerkinCoercivity.quadratic W u (applyK W (fun m k => (σ m*σ k) • fullKernel A H m k) u) =
      GalerkinCoercivity.quadratic W z (applyK W (fullKernel A H) z) := by
    simp only [GalerkinCoercivity.quadratic,applyK,z,filterMode,ContinuousLinearMap.smul_apply,
      RCLike.real_smul_eq_coe_smul (K:=ℂ), Complex.ofReal_mul, map_smul, inner_sum, Complex.re_sum,
      inner_smul_right,inner_smul_left,Complex.conj_ofReal,mul_assoc]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro k _
    apply congrArg Complex.re
    let h := ⟪u m, (fullKernel A H m k) (u k)⟫_ℂ
    change ((σ m*σ k : ℝ):ℂ)*h = (σ k:ℂ)*((σ m:ℂ)*h)
    rw [Complex.ofReal_mul]
    ring
  have split := principal_production W σ out A H u hv vs asum
  have plus (K J : Kernel E) : GalerkinCoercivity.quadratic W u (applyK W (fun m k => K m k+J m k) u) =
      GalerkinCoercivity.quadratic W u (applyK W K u) + GalerkinCoercivity.quadratic W u (applyK W J u) := by
    simp only [GalerkinCoercivity.quadratic,applyK,ContinuousLinearMap.add_apply, inner_add_right,
      Finset.sum_add_distrib, Complex.add_re]
  rw [plus,twist] at split
  change _ = GalerkinCoercivity.quadratic W z (applyK W (fullKernel A H) z) + G at split
  change _ ≤ (L+2*(4*C*R)*(a*R))*_ 
  nlinarith only [split,eg,bx,by',main,mul_le_mul_of_nonneg_left contract hL]

#print axioms uniform_principal
end
end Schlafli.PrincipalRateBound
