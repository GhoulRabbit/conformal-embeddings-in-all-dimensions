import Schlafli.SmoothGalerkinLimitDataJets
import Schlafli.SpatialJetGradient

namespace Schlafli.PhysicalInputJetTower
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitJets SmoothGalerkinLimitRhs SmoothGalerkinLimitSolution DifferentiatedGalerkinData
open SmoothGalerkinLimitSpectral SmoothGalerkinLimitJetTime SmoothGalerkinLimitDataJets
open SpatialJetGradient
open scoped ContDiff Topology
noncomputable section
abbrev P := ℝ × (ℝ × ℝ)
def lift {a b : ℝ} (ab : a ≤ b) (U : Slab a b) (p : P) : ℂ := slice ab U p.1 (dx p.2)
def region (a b : ℝ) : Set P := Ioo a b ×ˢ univ

private theorem point_surj (x : Space) : ∃ a b, point a b=x := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (x 1)
  refine ⟨a,b,?_⟩; ext i; fin_cases i <;> assumption
private theorem tx (x y r : ℝ) : shift 0 r + point x y = point (r+x) y := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]
private theorem ty (x y r : ℝ) : shift 1 r + point x y = point x (r+y) := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]

theorem tower {a b : ℝ} (z : Mode → Trace a b) (h : HasJets z) :
    SpatialJetCalculus.Tower (jets z) := by
  intro d s t x r
  obtain ⟨x,y,rfl⟩ := point_surj x
  fin_cases d
  · change HasDerivAt (fun h => jets z s (t,shift 0 h+point x y)) (jets z (0::s) (t,shift 0 r+point x y)) r
    simp only [tx]
    simpa only [Function.comp_def,id_eq,one_smul] using
      ((h s t (r+x) y).1.scomp r ((hasDerivAt_id r).add_const x))
  · change HasDerivAt (fun h => jets z s (t,shift 1 h+point x y)) (jets z (1::s) (t,shift 1 r+point x y)) r
    simp only [ty]
    simpa only [Function.comp_def,id_eq,one_smul] using
      ((h s t x (r+y)).2.scomp r ((hasDerivAt_id r).add_const y))

private theorem direction_x {a b : ℝ} (ab : a≤b) (z : Mode → Trace a b) (h : HasJets z)
    (s : List (Fin 2)) (p : P) (hd : DifferentiableAt ℝ (lift ab (jets z s)) p) :
    fderiv ℝ (lift ab (jets z s)) p (0,1,0) = lift ab (jets z (0::s)) p := by
  let g := fun r : ℝ => (p.1,r,p.2.2)
  have dg : HasDerivAt g (0,1,0) p.2.1 :=
    (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2.2))
  have hc := hd.hasFDerivAt.comp_hasDerivAt p.2.1 dg
  exact hc.unique (h s (projIcc a b ab p.1) p.2.1 p.2.2).1

private theorem direction_y {a b : ℝ} (ab : a≤b) (z : Mode → Trace a b) (h : HasJets z)
    (s : List (Fin 2)) (p : P) (hd : DifferentiableAt ℝ (lift ab (jets z s)) p) :
    fderiv ℝ (lift ab (jets z s)) p (0,0,1) = lift ab (jets z (1::s)) p := by
  let g := fun r : ℝ => (p.1,p.2.1,r)
  have dg : HasDerivAt g (0,0,1) p.2.2 :=
    (hasDerivAt_const _ p.1).prodMk ((hasDerivAt_const _ p.2.1).prodMk (hasDerivAt_id _))
  have hc := hd.hasFDerivAt.comp_hasDerivAt p.2.2 dg
  exact hc.unique (h s (projIcc a b ab p.1) p.2.1 p.2.2).2

/-- Genuine joint smoothness of the base field gives genuine joint smoothness of
every spatial jet, by evaluating the differential of the preceding field at a
fixed spatial coordinate vector. No derivative on the time boundary is used. -/
theorem smooth_jets {a b : ℝ} (ab : a≤b) (z : Mode → Trace a b) (h : HasJets z)
    (base : ContDiffOn ℝ ∞ (lift ab (jets z [])) (region a b)) :
    ∀ s, ContDiffOn ℝ ∞ (lift ab (jets z s)) (region a b) := by
  intro s
  induction s with
  | nil => exact base
  | cons d s ih =>
    have op : IsOpen (region a b) := isOpen_Ioo.prod isOpen_univ
    have der : ContDiffOn ℝ ∞ (fderiv ℝ (lift ab (jets z s))) (region a b) :=
      ih.fderiv_of_isOpen op (by simp)
    have df (p : P) (hp : p∈region a b) := (ih.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)
    fin_cases d
    · exact (der.clm_apply (contDiffOn_const (c:=((0,1,0):P)))).congr (fun p hp => (direction_x ab z h s p (df p hp)).symm)
    · exact (der.clm_apply (contDiffOn_const (c:=((0,0,1):P)))).congr (fun p hp => (direction_y ab z h s p (df p hp)).symm)

/-- Supply exactly the closed-slab tower and open-strip joint smoothness
required of each input in SpatialJetSmooth.joint_smooth. The uniform bounds
are precisely the original physical pure-derivative orders. -/
theorem from_physical_field {a b : ℝ} (ab : a≤b) (F : Slab a b)
    (bd : ∀ m : ℕ, 0<m → ∃ B : ℝ, ∀ t : Time a b, PureBound (m+3) (F.curry t) B)
    (base : ContDiffOn ℝ ∞ (lift ab F) (region a b)) :
    let family := jets (amplitudes F)
    family []=F ∧ SpatialJetCalculus.Tower family ∧
      ∀ s, ContDiffOn ℝ ∞ (lift ab (family s)) (region a b) := by
  intro U
  have hz := rapid_of_pure F bd
  have h := series_jets _ hz
  have e := synthesis F hz
  exact ⟨e,tower _ h,smooth_jets ab _ h (e.symm ▸ base)⟩

#print axioms from_physical_field
end
end Schlafli.PhysicalInputJetTower