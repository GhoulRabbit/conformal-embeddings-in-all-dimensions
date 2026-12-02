import Schlafli.SmoothGalerkinLimitJetTime

namespace Schlafli.SmoothGalerkinLimitDataJets
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitJets SmoothGalerkinLimitRhs SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open DifferentiatedGalerkinTame SmoothGalerkinLimitSpectral SmoothGalerkinLimitJetTime
open scoped Topology
noncomputable section

def amplitudes {a b : ℝ} (F : Slab a b) (k : Mode) : Trace a b :=
  .mkOfCompact ⟨fun t => coeff k (F.curry t), (coeff k).continuous.comp F.curry.continuous⟩

theorem rapid_of_pure {a b : ℝ} (F : Slab a b)
    (h : ∀ m : ℕ, 0<m → ∃ B : ℝ, ∀ t : Time a b, PureBound (m+3) (F.curry t) B) :
    Rapid (amplitudes F) := by
  intro s
  obtain ⟨B,hB⟩ := h (s+1) (by omega)
  let R := (3:ℝ)^((s+1)+3)*max B 0
  have r : 0 ≤ R := mul_nonneg (by positivity) (le_max_right _ _)
  refine ⟨R,r,fun k => ?_⟩
  rw [←le_div_iff₀ (pow_pos (growth_pos _) _)]
  apply (BoundedContinuousFunction.norm_le (div_nonneg r (pow_nonneg (growth_pos _).le _))).mpr
  intro t
  change ‖coeff k (F.curry t)‖ ≤ R/growth k^s
  rw [le_div_iff₀ (pow_pos (growth_pos _) _),mul_comm]
  have one : 1 ≤ rho k := by unfold rho; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have dec : decay k ≤ 1 := by
    change 1 / growth k^3 ≤ 1
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _) : 1≤growth k)) |>.trans_eq (by norm_num)
  have z : 0≤decay k := FourierSchur.latticeWeight_nonneg 3 _
  refine (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (growth_pos _).le (growth_rho k) _).trans
    (pow_le_pow_right₀ one (by omega : s≤s+1))) (norm_nonneg _)).trans ((decay_of_pure (s+1) _ (hB t) k).trans ?_)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left B 0) (by positivity)) dec z r).trans_eq (mul_one _)

theorem series_jets {a b : ℝ} (z : Mode → Trace a b) (h : Rapid z) : HasJets z := by
  classical
  let P (s : List (Fin 2)) (T : Finset Mode) : Slab a b := ∑ k ∈ T, symbol s k • waveTrace k (z k)
  have cv (s : List (Fin 2)) : Tendsto (P s) atTop (𝓝 (jets z s)) :=
    (weighted_summable z h (symbol s) s.length (by positivity) (growth_symbol s)).hasSum
  have pass (p : ℝ → Space) (s : List (Fin 2)) (d : Fin 2) (t : Time a b)
      (dp : ∀ k x, HasDerivAt (fun r => mFourier k (p r)) (mult k d*mFourier k (p x)) x) (x : ℝ) :
      HasDerivAt (fun r => jets z s (t,p r)) (jets z (d::s) (t,p x)) x := by
    apply hasDerivAt_of_tendstoUniformly (l:=(atTop : Filter (Finset Mode)))
      (f:=fun T r => P s T (t,p r)) (f':=fun T r => P (d::s) T (t,p r))
      (g:=fun r => jets z s (t,p r)) (g':=fun r => jets z (d::s) (t,p r))
    · rw [Metric.tendstoUniformly_iff]
      intro ε he; filter_upwards [Metric.tendsto_nhds.mp (cv (d::s)) ε he] with T hT y
      exact ((ContinuousMap.dist_apply_le_dist (t,p y)).trans_lt (by simpa [dist_comm] using hT))
    · apply Eventually.of_forall; intro T y
      simp only [P,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,symbol]
      change HasDerivAt (fun r => ∑ k ∈ T, symbol s k*(z k t*mFourier k (p r)))
        (∑ k ∈ T, (mult k d*symbol s k)*(z k t*mFourier k (p y))) y
      convert HasDerivAt.sum (u:=T) (fun k _ => ((dp k y).const_mul (z k t)).const_mul (symbol s k)) using 1
      apply Finset.sum_congr rfl; intro k _; ring
    · exact fun y => (continuous_eval_const (t,p y)).tendsto _ |>.comp (cv s)
  intro s t x y
  exact ⟨pass (fun r => point r y) s 0 t (fun k r => coord_x k r y) x,
    pass (fun r => point x r) s 1 t (fun k r => coord_y k x r) y⟩

theorem synthesis {a b : ℝ} (F : Slab a b) (h : Rapid (amplitudes F)) : jets (amplitudes F) []=F := by
  ext x
  have eqn : sliceMap x.1 (jets (amplitudes F) [])=F.curry x.1 := by
    apply coeff_ext; intro k
    exact (recover _ h (fun _ => 1) 0 zero_le_one (fun _ => by simp) x.1 k).trans (one_mul _)
  exact congrArg (fun V : Field => V x.2) eqn

/-- On compact time strips, the original all-order uniform *pure* derivative
bounds alone imply jointly continuous towers for each coefficient/forcing field. -/
theorem tower_of_pure {a b : ℝ} (F : Slab a b)
    (h : ∀ m : ℕ, 0<m → ∃ B : ℝ, ∀ t : Time a b, PureBound (m+3) (F.curry t) B)
    (j : Fin 2) (p : ℕ) : Tower j p F := by
  have r := rapid_of_pure F h
  simpa only [one_smul,synthesis F r] using jets_tower _ (series_jets _ r) j p [] 1

/-- The original coefficient and source derivative bounds give the physical
time derivative of every actual spatial jet. The right side is the
corresponding continuous spatial jet of the *whole* physical RHS. -/
theorem physical_jets {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) (z : Index → Trace a b)
    (P F : ℕ → ℝ) (data : ∀ m : ℕ, 0<m → ∀ t : Time a b,
      DataAt m (fun j i l => (A j i l).curry t) (fun i l => (B i l).curry t)
        (fun i => (f i).curry t) (P m) (F m))
    (rapid : ∀ i, Rapid (fun k => z (i,k))) :
    let V := fun i => jets (fun k => z (i,k)) []
    let D := fun d i => jets (fun k => z (i,k)) [d]
    let G := Rhs A B f V D
    (∀ i t, t∈Icc a b → HasDerivWithinAt (slice ab (V i)) (slice ab (G i) t) (Icc a b) t) →
      (∀ i, HasJets (amplitudes (G i)) ∧ jets (amplitudes (G i)) []=G i) ∧
      ∀ (s : List (Fin 2)) i t, t∈Ioo a b →
        HasDerivAt (slice ab (jets (fun k => z (i,k)) s))
          (slice ab (jets (amplitudes (G i)) s) t) t := by
  intro V D G eqn
  have hz (i) := series_jets _ (rapid i)
  have hA p j d i l := tower_of_pure (A d i l) (fun m hm => ⟨P m,fun t => (data m hm t).firstOrder d i l⟩) j p
  have hB p j i l := tower_of_pure (B i l) (fun m hm => ⟨P m,fun t => (data m hm t).orderZero i l⟩) j p
  have hf p j i := tower_of_pure (f i) (fun m hm => ⟨F m,fun t => (data m hm t).forcing i⟩) j p
  have gr (i) : Rapid (amplitudes (G i)) := by
    apply rapid_of_pure
    intro m hm
    obtain ⟨C,_,bd⟩ := rhs_all_bounds ab A B f z hA hB hf hz (m+3) i
    refine ⟨C,fun t => ?_⟩
    have h := bd t t.property
    simpa only [slice,projIcc_of_mem ab t.property] using h
  refine ⟨fun i => ⟨series_jets _ (gr i),synthesis _ (gr i)⟩,?_⟩
  intro s i t ht
  have d := jet_time ab A B f z hA hB hf hz rapid eqn s i t ht
  have eq : PhysicalTimeMultipliers.applySymbol (symbol s) (slice ab (G i) t)
      = slice ab (jets (amplitudes (G i)) s) t := by
    have h := multiplier_eq _ (gr i) (symbol s) s.length (by positivity) (growth_symbol s) (projIcc a b ab t)
    change PhysicalTimeMultipliers.applySymbol (symbol s) (slice ab (jets (amplitudes (G i)) []) t)
      = slice ab (jets (amplitudes (G i)) s) t at h
    rwa [synthesis _ (gr i)] at h
  exact eq ▸ d

#print axioms physical_jets
#print axioms tower_of_pure
end
end Schlafli.SmoothGalerkinLimitDataJets