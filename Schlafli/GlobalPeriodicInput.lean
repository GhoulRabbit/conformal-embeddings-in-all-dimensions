import Schlafli.PhysicalInputJetTower
import Schlafli.SpatialJetFourier

namespace Schlafli.GlobalPeriodicInput
open Set Filter Topology PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open DifferentiatedGalerkinData SpatialJetCalculus SpatialJetGradient
open scoped Topology ContDiff
noncomputable section
abbrev P := ℝ × (ℝ × ℝ)
abbrev R := ℝ × Space
def chart : P → R := Prod.map id dx
def pull (F : R → ℂ) : P → ℂ := F ∘ chart

theorem open_chart : IsOpenQuotientMap chart := by
  let q : ℝ → UnitAddCircle := fun x => x
  have ho : IsOpenQuotientMap q := QuotientAddGroup.isOpenQuotientMap_mk
  let e := (Homeomorph.piFinTwo (fun _ => UnitAddCircle)).symm
  have eqn : dx = e ∘ Prod.map q q := by
    funext p; ext j; fin_cases j <;> rfl
  change IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) dx)
  rw [eqn]
  exact IsOpenQuotientMap.id.prodMap (e.isOpenQuotientMap.comp (ho.prodMap ho))

def along (d : Fin 2) (F : R → ℂ) (p : R) : ℂ :=
  deriv (fun r : ℝ => F (p.1,shift d r+p.2)) 0

def word (F : R → ℂ) : Word → R → ℂ
    | [] => F
    | d::s => along d (word F s)

def axis (d : Fin 2) : P := if d=0 then (0,1,0) else (0,0,1)
def move (d : Fin 2) (p : P) (r : ℝ) : P := p+r • axis d

private theorem xshift (x y r : ℝ) : shift 0 r + point x y = point (x+r) y := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply,add_comm]
private theorem yshift (x y r : ℝ) : shift 1 r + point x y = point x (y+r) := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply,add_comm]

private theorem move_chart (d : Fin 2) (p : P) (r : ℝ) :
    chart (move d p r) = (p.1,shift d r+(chart p).2) := by
  fin_cases d
  · change (p.1+r*0,point (p.2.1+r*1) (p.2.2+r*0))=(p.1,shift 0 r+point p.2.1 p.2.2)
    simp [xshift]
  · change (p.1+r*0,point (p.2.1+r*0) (p.2.2+r*1))=(p.1,shift 1 r+point p.2.1 p.2.2)
    simp [yshift]

private theorem move_deriv (d : Fin 2) (p : P) (r : ℝ) : HasDerivAt (move d p) (axis d) r := by
  simpa only [move,id_eq,one_smul] using (((hasDerivAt_id r).smul_const (axis d)).const_add p)

private theorem deriv_move (F : R → ℂ) (h : Differentiable ℝ (pull F)) (d : Fin 2) (p : P) (r : ℝ) :
    HasDerivAt (fun v : ℝ => F (p.1,shift d v+(chart p).2))
      (fderiv ℝ (pull F) (move d p r) (axis d)) r := by
  have e := (h (move d p r)).hasFDerivAt.comp_hasDerivAt r (move_deriv d p r)
  simpa only [pull,Function.comp_def,move_chart] using e

private theorem along_eq (F : R → ℂ) (h : Differentiable ℝ (pull F)) (d : Fin 2) (p : P) :
    pull (along d F) p = fderiv ℝ (pull F) p (axis d) := by
  simpa only [pull,Function.comp_apply,chart,Prod.map_fst,id_eq,along,move,zero_smul,add_zero] using (deriv_move F h d p 0).deriv

theorem smooth_words (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) :
    ∀ s, ContDiff ℝ ∞ (pull (word F s)) := by
  intro s
  induction s with
  | nil => exact h
  | cons d s ih =>
    rw [show pull (word F (d::s)) = fun p => fderiv ℝ (pull (word F s)) p (axis d) from
      funext (along_eq _ (ih.differentiable (by simp)) d)]
    exact (ih.fderiv_right (by simp : (∞:WithTop ℕ∞)+1≤∞)).clm_apply contDiff_const

theorem words_cont (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (s : Word) : Continuous (word F s) :=
  open_chart.continuous_comp_iff.mp (smooth_words F h s).continuous

def family (a b : ℝ) (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (s : Word) : Slab a b :=
  ⟨fun p => word F s (p.1.val,p.2),(words_cont F h s).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

theorem tower (a b : ℝ) (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) : Tower (family a b F h) := by
  intro d s t x r
  obtain ⟨p,hp⟩ := open_chart.surjective (t.val,x)
  have e := deriv_move (word F s) ((smooth_words F h s).differentiable (by simp)) d p r
  have idn := along_eq (word F s) ((smooth_words F h s).differentiable (by simp)) d (move d p r)
  change word F (d::s) (chart (move d p r)) = _ at idn
  rw [move_chart] at idn
  rw [←idn] at e
  have ht : p.1=t.val := congrArg Prod.fst hp
  have hx : (chart p).2=x := congrArg Prod.snd hp
  simpa only [ht,hx] using e

theorem regular (a b : ℝ) (ab : a≤b) (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (s : Word) :
    ContDiffOn ℝ ∞ (PhysicalInputJetTower.lift ab (family a b F h s)) (PhysicalInputJetTower.region a b) := by
  apply (smooth_words F h s).contDiffOn.congr
  intro p hp
  change word F s ((projIcc a b ab p.1).val,dx p.2) = word F s (p.1,dx p.2)
  rw [projIcc_of_mem ab ⟨hp.1.1.le,hp.1.2.le⟩]

/-- On every closed finite time strip, each globally smooth periodic datum
has all the normalized physical pure derivative bounds used for the Galerkin
energy conditions, directly from its Euclidean lift. -/
theorem raw_bounds (a b : ℝ) (ab : a≤b) (F : R → ℂ) (h : ContDiff ℝ ∞ (pull F)) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ t ∈ Icc a b, PureBound p (slice ab (family a b F h []) t) C :=
  SpatialJetFourier.uniform_pure ab _ (tower a b F h) [] p

#print axioms raw_bounds
#print axioms regular
end
end Schlafli.GlobalPeriodicInput