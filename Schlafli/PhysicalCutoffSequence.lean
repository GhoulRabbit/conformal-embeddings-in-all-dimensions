import Schlafli.GeometricFourierControl
import Schlafli.GeometricHigherOrderForms

namespace Schlafli.PhysicalCutoffSequence
open Set Filter PhysicalGalerkin TorusEvolutionEnergy FourierCoupling ActualTorusStability
open FilteredEvolution
open scoped Topology
noncomputable section

def N (n : ℕ) : ℝ := (n:ℝ)+2
def side (n : ℕ) : ℕ := 2*(n+2)
def height (k : Freq) : ℕ := max k.1.natAbs k.2.natAbs

def box (n : ℕ) : Finset Freq :=
  let s := Finset.Icc (-(side n : ℤ)) (side n : ℤ)
  s ×ˢ s

def window (n : ℕ) : Finset Mode := (box n).image mode
def multiplier (n : ℕ) := modeSigma (N n)

theorem one_le_N (n : ℕ) : 1 ≤ N n := by unfold N; linarith [Nat.cast_nonneg (α:=ℝ) n]
private theorem N_pos (n : ℕ) : 0 < N n := lt_of_lt_of_le (by norm_num) (one_le_N n)

private theorem in_interval (v : ℤ) (r : ℕ) :
    -(r : ℤ) ≤ v ∧ v ≤ (r : ℤ) ↔ v.natAbs ≤ r := by
  cases v <;> simp <;> omega

theorem mem_box (n : ℕ) (k : Freq) : k ∈ box n ↔ height k ≤ side n := by
  simp only [box,Finset.mem_product,Finset.mem_Icc,in_interval,height,max_le_iff]

private theorem mode_pair (k : Mode) : mode (pair k)=k := by ext i; fin_cases i <;> rfl
private theorem pair_mode (k : Freq) : pair (mode k)=k := by cases k; rfl

theorem mem_window (n : ℕ) (k : Mode) : k ∈ window n ↔ height (pair k) ≤ side n := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    rw [pair_mode]; exact (mem_box _ _).mp hj
  · intro h
    exact Finset.mem_image.mpr ⟨pair k,(mem_box _ _).mpr h,mode_pair k⟩

theorem positions_eq (n : ℕ) : positions (window n) = box n := by
  ext k
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (mem_box _ _).mpr ((mem_window _ _).mp hj)
  · intro h
    exact Finset.mem_image.mpr ⟨mode k,Finset.mem_image.mpr ⟨k,h,rfl⟩,pair_mode k⟩

theorem monotone_window : Monotone window := by
  intro n m h k hk
  apply (mem_window _ _).mpr
  exact ((mem_window _ _).mp hk).trans (by unfold side; omega)

theorem cofinal : Tendsto window atTop atTop := by
  apply tendsto_atTop.mpr
  intro S
  filter_upwards [eventually_ge_atTop (S.sup (fun k => height (pair k)))] with n hn
  intro k hk
  apply (mem_window _ _).mpr
  exact (Finset.le_sup (f:=fun k => height (pair k)) hk).trans (hn.trans (by unfold side; omega))

private theorem scaled_norm (n : ℕ) (k : Freq) :
    ‖(N n)⁻¹ • CutoffCommutator.coord k‖ = (height k : ℝ) / N n := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (N_pos n).le)]
  simp [height,CutoffCommutator.coord,Prod.norm_def,Real.norm_eq_abs,Int.cast_natAbs,
    Nat.cast_max,div_eq_inv_mul]

theorem off_lattice (n : ℕ) (k : Freq) (hk : k ∉ positions (window n)) : sigma (N n) k = 0 := by
  rw [positions_eq,mem_box] at hk
  apply profile_outer
  rw [scaled_norm,le_div_iff₀ (N_pos _)]
  have h : (side n : ℝ) ≤ height k := by exact_mod_cast (le_of_lt (not_le.mp hk))
  simpa [side,N] using h

theorem off (n : ℕ) (k : Mode) (hk : k ∉ window n) : multiplier n k = 0 := by
  apply off_lattice
  rw [positions_eq,mem_box]
  exact fun h => hk ((mem_window _ _).mpr h)

theorem bounded (n : ℕ) (k : Mode) : |multiplier n k| ≤ 1 := by
  have e := profile_range ((N n)⁻¹ • CutoffCommutator.coord (pair k))
  exact (abs_of_nonneg e.1).le.trans e.2

/-- Every fixed physical mode is passed exactly, starting at a concrete index. -/
theorem exact_core (k : Mode) (n : ℕ) (h : height (pair k) ≤ n+2) : multiplier n k = 1 := by
  apply profile_core
  rw [scaled_norm,div_le_one (N_pos _)]
  unfold N
  exact_mod_cast h

theorem eventually_exact (k : Mode) : ∀ᶠ n in atTop, multiplier n k = 1 := by
  filter_upwards [eventually_ge_atTop (height (pair k))] with n hn
  exact exact_core k n (by omega)

theorem approx (k : Mode) : Tendsto (fun n => (multiplier n k:ℂ)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_exact k] with n hn
  simp only [hn,Complex.ofReal_one]

open ThreeMovingPencil ThreeMovingGeometry GeometricFourierControl FrequencyGain GeometricSymbolEnergy

/-- A single reference and the actual real coefficient matrices produce the same five
uniform forms for the whole explicit exhaustion used in the limiting PDE. -/
theorem reference_forms {a b : ℝ} (hab : a < b) (z : Jet) (hz : Good z)
    (D : ℝ → Fin 2 → PrincipalBridge.Torus → ThreePolynomialEnergy.Mat)
    (cd : ∀ t j i l, Continuous (fun y => D t j y i l)) (B : ℝ → Block)
    (CA CB : ℝ) (ha : 0 ≤ CA) (hb : 0 ≤ CB)
    (aReg : ∀ t ∈ Icc a b, ∀ j, EntryFour (realBlock (D t j) (cd t j)) CA)
    (bReg : ∀ t ∈ Icc a b, EntryFour (B t) CB)
    (CF C L : Index → ℝ) (hCF : ∀ i, 0 ≤ CF i) (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (small : (∑ i, CF i*‖unitOp i‖)*radius4 ≤ 81/1600)
    (fCont : ∀ t i k, Continuous (perturb (D t) z i (w k)).uncurry)
    (fReg : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (perturb (D t) z i (w k)) (CF i))
    (reg : ∀ t ∈ Icc a b, ∀ i d, d ∈ directions → PeriodicFour (gramEntry (D t) i d) (C i))
    (diff : ∀ t ∈ Icc a b, ∀ i d e, d ∈ directions → e ∈ directions →
      PeriodicFour (fun x y => gramEntry (D t) i d x y-gramEntry (D t) i e x y) (L i*‖d-e‖))
    (Ft : ℝ → Index → Direction → ℝ → ℝ → ℂ) (T : Index → ℝ) (ht : ∀ i, 0 ≤ T i)
    (regt : ∀ t ∈ Icc a b, ∀ i k, PeriodicFour (Ft t i (w k)) (T i))
    (contFt : ∀ i k, Continuous (fun p : ℝ × (ℝ × ℝ) => Ft p.1 i (w k) p.2.1 p.2.2))
    (der : ∀ t ∈ Icc a b, ∀ i k, ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r => perturb (D r) z i (w k) x y) (Ft t i (w k) x y) (Icc a b) t) :
    ∃ M G H : ℝ, 0 ≤ M ∧ 0 ≤ G ∧ 0 ≤ H ∧ ∀ n,
      DifferentiatedGalerkinClosed.Forms (a:=a) (b:=b) (window n)
        (fun t => geometricField z w unitOp (perturb (D t) z))
        (fun t => CutoffCommutator.symCell (fun d k => symbolCoeff unitOp (Ft t) d (w k)))
        (multiplier n) (fun t j => realBlock (D t j) (cd t j)) B (81/1600) M G H := by
  let A := fun t j => realBlock (D t j) (cd t j)
  have control := of_reference (Icc a b) z A B D (fun t _ j => field_realBlock (D t j) (cd t j))
    CA CB ha hb aReg bReg CF C L hc hl fReg reg diff
  obtain ⟨M,G,H,hM,hG,hH,forms⟩ := GeometricHigherOrderForms.geometric_forms hab z hz w
    (fun _ => GeometricFourierPencil.unit_direction _) unitOp (fun t => perturb (D t) z)
    Ft CF T hCF ht small fCont fReg regt contFt der A B control
  exact ⟨M,G,H,hM,hG,hH,fun n => forms (window n) (one_le_N n) (off_lattice n)⟩

#print axioms reference_forms
#print axioms cofinal
#print axioms off_lattice
#print axioms approx
end
end Schlafli.PhysicalCutoffSequence
