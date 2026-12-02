import Conformal49.OscillatoryEstimates
import Conformal49.IntegralJets

/-! Polynomial frequency bounds for smooth families in the space and direction
parameters. These estimates apply to the solution fields as well as to their
defects. -/
namespace Conformal49.RadialEstimates
open Set Filter
open scoped Topology ContDiff Interval
noncomputable section
variable {D A B V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Order (U : Set D) (m : ℕ) (f : ℝ → D → V) : Prop where
  smooth : ∀ r ≥ 1, ContDiffOn ℝ ∞ (f r) U
  jets : ∀ K : Set D, IsCompact K → K ⊆ U → ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ r ≥ 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ s (f r) x‖ ≤ C * r^(m+s)

namespace Order
variable {U : Set D} {m n : ℕ} {f g : ℝ → D → V}

theorem promote (hf : Order U m f) (h : m ≤ n) : Order U n f := by
  refine ⟨hf.smooth,?_⟩
  intro K co sub s
  obtain ⟨C,hC,b⟩ := hf.jets K co sub s
  exact ⟨C,hC,fun r hr x hx => (b r hr x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) hC)⟩

theorem fixed (uo : IsOpen U) {u : D → V} (hu : ContDiffOn ℝ ∞ u U) : Order U 0 (fun _ => u) := by
  refine ⟨fun _ _ => hu,?_⟩
  intro K co sub s
  obtain ⟨M,hM,bd⟩ := OscillatoryEstimates.compact_jets uo co sub hu s
  exact ⟨M,by linarith,fun r hr x hx => (bd s le_rfl x hx).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hr))⟩

theorem add (uo : IsOpen U) (hf : Order U m f) (hg : Order U m g) :
    Order U m (fun r x => f r x + g r x) := by
  refine ⟨fun r hr => (hf.smooth r hr).add (hg.smooth r hr),?_⟩
  intro K co sub s
  obtain ⟨C,hC,h⟩ := hf.jets K co sub s
  obtain ⟨M,hM,b⟩ := hg.jets K co sub s
  refine ⟨C+M,add_nonneg hC hM,?_⟩
  intro r hr x hx
  have atx := uo.mem_nhds (sub hx)
  rw [iteratedFDeriv_add_apply' (((hf.smooth r hr).contDiffAt atx).of_le (WithTop.coe_le_coe.mpr le_top))
    (((hg.smooth r hr).contDiffAt atx).of_le (WithTop.coe_le_coe.mpr le_top)),add_mul]
  exact norm_add_le_of_le (h r hr x hx) (b r hr x hx)

theorem sum {I : Type*} (uo : IsOpen U) (S : Finset I) (v : I → ℝ → D → V)
    (h : ∀ i ∈ S, Order U m (v i)) : Order U m (fun r x => ∑ i ∈ S, v i r x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (fixed uo (contDiffOn_const (c := (0:V)))).promote (Nat.zero_le m)
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using add uo (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem bilinear (uo : IsOpen U) (L : A →L[ℝ] B →L[ℝ] V) {f : ℝ → D → A} {g : ℝ → D → B}
    (hf : Order U m f) (hg : Order U n g) : Order U (m+n) (fun r x => L (f r x) (g r x)) := by
  refine ⟨fun r hr => (L.contDiff.comp_contDiffOn (hf.smooth r hr)).clm_apply (hg.smooth r hr),?_⟩
  intro K co sub s
  choose C pos bound using hf.jets K co sub
  choose M nn magn using hg.jets K co sub
  let c := ∑ j ∈ Finset.range (s+1), (s.choose j : ℝ) * C j * M (s-j)
  have cn : 0 ≤ c := Finset.sum_nonneg fun j _ => by have := pos j; have := nn (s-j); positivity
  refine ⟨‖L‖*c,mul_nonneg L.opNorm_nonneg cn,?_⟩
  intro r hr x hx
  have est := L.norm_iteratedFDerivWithin_le_of_bilinear (hf.smooth r hr) (hg.smooth r hr) uo.uniqueDiffOn
    (sub hx) (n := s) (WithTop.coe_le_coe.mpr le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ uo (sub hx)] at est
  apply est.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ L.opNorm_nonneg
  dsimp only [c]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum; intro j hj
  have js : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  calc
    _ ≤ ((s.choose j : ℝ) * (C j * r^(m+j))) * (M (s-j) * r^(n+(s-j))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (bound j r hr x hx) (by positivity)) (magn (s-j) r hr x hx)
        (norm_nonneg _) (by have := pos j; positivity)
    _ = (s.choose j : ℝ) * C j * M (s-j) * (r^(m+j) * r^(n+(s-j))) := by ring
    _ = _ := by rw [← pow_add,show m+j+(n+(s-j)) = m+n+s by omega]

theorem derivative (uo : IsOpen U) (hf : Order U m f) : Order U (m+1) (fun r => fderiv ℝ (f r)) := by
  refine ⟨fun r hr => (hf.smooth r hr).fderiv_of_isOpen uo (by simp),?_⟩
  intro K co sub s
  obtain ⟨C,hC,b⟩ := hf.jets K co sub (s+1)
  exact ⟨C,hC,fun r hr x hx => by simpa only [norm_iteratedFDeriv_fderiv,show m+1+s = m+(s+1) by omega] using b r hr x hx⟩

theorem time_integral {U : Set (ℝ × D)} (uo : IsOpen U) [ProperSpace D] [FiniteDimensional ℝ D] [CompleteSpace V]
    {f : ℝ → ℝ × D → V} (hf : Order U m f) {O : Set D} (oo : IsOpen O) {T : ℝ}
    (line : ∀ p ∈ O, ∀ t ∈ uIcc 0 T, (t,p) ∈ U) : Order O m (fun r => ParameterIntegral.integral T (f r)) := by
  refine ⟨fun r hr p hp => (ParameterIntegral.local_data uo (hf.smooth r hr) (line p hp)).1.contDiffWithinAt,?_⟩
  intro K co sub s
  obtain ⟨C,hC,bd⟩ := hf.jets (uIcc 0 T ×ˢ K) (isCompact_uIcc.prod co) (fun q hq => line _ (sub hq.2) _ hq.1) s
  refine ⟨|T| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro r hr x hx
  exact (IntegralJets.norm_bound uo (hf.smooth r hr) oo line s (sub hx) (C := C*r^(m+s))
    (by positivity) (fun t ht => bd r hr (t,x) ⟨ht,hx⟩)).trans_eq (mul_assoc ..).symm

/-- Pullback by a parameter map independent of the radial frequency. -/
theorem pullback {O : Set A} (oo : IsOpen O) (uo : IsOpen U) (hf : Order U m f)
    {k : A → D} (sk : ContDiffOn ℝ ∞ k O) (into : MapsTo k O U) : Order O m (fun r => f r ∘ k) := by
  refine ⟨fun r hr => (hf.smooth r hr).comp sk into,?_⟩
  intro K co sub s
  have kc := co.image_of_continuousOn (sk.continuousOn.mono sub)
  have ki : k '' K ⊆ U := Set.image_subset_iff.mpr fun x hx => into (sub hx)
  choose C pos bound using hf.jets (k '' K) kc ki
  let M := ∑ j ∈ Finset.range (s+1), C j
  have nn : 0 ≤ M := Finset.sum_nonneg (fun j _ => pos j)
  have bigger {j : ℕ} (h : j ≤ s) : C j ≤ M := Finset.single_le_sum (fun i _ => pos i) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  obtain ⟨d,hd,der⟩ := OscillatoryEstimates.compact_jets oo co sub sk s
  refine ⟨s.factorial * M * d^s,by positivity,?_⟩
  intro r hr x hx
  have est := norm_iteratedFDerivWithin_comp_le (hf.smooth r hr) sk (n := s) (WithTop.coe_le_coe.mpr le_top)
    uo.uniqueDiffOn oo.uniqueDiffOn into (sub hx) (C := M*r^(m+s)) (D := d)
    (fun j hj => by
      rw [iteratedFDerivWithin_of_isOpen _ uo (into (sub hx))]
      exact (bound j r hr (k x) (mem_image_of_mem k hx)).trans
        (mul_le_mul (bigger hj) (pow_le_pow_right₀ hr (by omega)) (by positivity) nn))
    (fun j hj _ => by
      rw [iteratedFDerivWithin_of_isOpen _ oo (sub hx)]
      exact (der j (by assumption) x hx).trans (le_self_pow₀ hd (by omega)))
  rw [iteratedFDerivWithin_of_isOpen _ oo (sub hx)] at est
  apply est.trans_eq
  ring

end Order
end
end Conformal49.RadialEstimates
