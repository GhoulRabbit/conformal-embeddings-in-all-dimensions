import Schlafli.SmoothGalerkinLimitJets
import Schlafli.DifferentiatedGalerkinData

namespace Schlafli.SmoothGalerkinLimitRhs
open Set Filter UnitAddTorus PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE
open SmoothGalerkinLimitSolution SmoothGalerkinLimitJets DifferentiatedGalerkinData
open scoped Topology
noncomputable section

def Axis {a b : ℝ} (j : Fin 2) (U D : Slab a b) : Prop :=
  ∀ (t : Time a b) (x : Space) (s : ℝ),
    HasDerivAt (fun r => U (t,shift j r+x)) (unitI*D (t,shift j s+x)) s

def Tower {a b : ℝ} (j : Fin 2) : ℕ → Slab a b → Prop
  | 0, _ => True
  | p+1, U => ∃ D, Axis j U D ∧ Tower j p D

theorem lower {a b : ℝ} {j : Fin 2} (p : ℕ) {U : Slab a b} (h : Tower j (p+1) U) :
    Tower j p U := by
  induction p generalizing U with
  | zero => trivial
  | succ p ih => obtain ⟨D,hd,tail⟩ := h; exact ⟨D,hd,ih tail⟩

theorem add {a b : ℝ} (j : Fin 2) (p : ℕ) {U V : Slab a b} (u : Tower j p U) (v : Tower j p V) :
    Tower j p (U+V) := by
  induction p generalizing U V with
  | zero => trivial
  | succ p ih =>
    obtain ⟨D,hd,hD⟩ := u; obtain ⟨L,hl,hL⟩ := v
    refine ⟨D+L,fun t x s => ?_,ih hD hL⟩
    simpa [mul_add] using (hd t x s).add (hl t x s)

theorem mul {a b : ℝ} (j : Fin 2) (p : ℕ) {U V : Slab a b} (u : Tower j p U) (v : Tower j p V) :
    Tower j p (U*V) := by
  induction p generalizing U V with
  | zero => trivial
  | succ p ih =>
    have u0 := lower p u; have v0 := lower p v
    obtain ⟨D,hd,hD⟩ := u; obtain ⟨L,hl,hL⟩ := v
    refine ⟨D*V+U*L,fun t x s => ?_,add j p (ih hD v0) (ih u0 hL)⟩
    convert (hd t x s).mul (hl t x s) using 1
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply]; ring

private theorem zero {a b : ℝ} (j : Fin 2) (p : ℕ) : Tower j p (0 : Slab a b) := by
  induction p with
  | zero => trivial
  | succ p ih => exact ⟨0,fun t x s => by simpa using hasDerivAt_const (c:=(0:ℂ)) s,ih⟩

private theorem sum {a b : ℝ} {K : Type*} (j : Fin 2) (p : ℕ) (S : Finset K) (F : K → Slab a b)
    (h : ∀ i ∈ S, Tower j p (F i)) : Tower j p (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (a:=a) (b:=b) j p)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact add j p (h i (Finset.mem_insert_self _ _)) (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem chain {a b : ℝ} (j : Fin 2) (p : ℕ) {U : Slab a b} (h : Tower j p U) :
    ∃ v : ℕ → Slab a b, v 0=U ∧ ∀ l<p, Axis j (v l) (v (l+1)) := by
  induction p generalizing U with
  | zero => exact ⟨fun _ => U,rfl,fun l hl => by omega⟩
  | succ p ih =>
    obtain ⟨D,hd,hD⟩ := h; obtain ⟨v,init,dv⟩ := ih hD
    refine ⟨fun l => Nat.casesOn l U v,rfl,?_⟩
    intro l hl
    cases l with
    | zero => change Axis j U (v 0); rw [init]; exact hd
    | succ l => exact dv l (by omega)

/-- The compact closed slab bounds every normalized last derivative, with a
single constant for all times and both coordinate axes. -/
theorem bound {a b : ℝ} (ab : a ≤ b) (p : ℕ) (U : Slab a b) (h : ∀ j, Tower j p U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, PureBound p (slice ab U t) C := by
  choose v init dv using fun j => chain j p (h j)
  let C := ‖U‖+‖v 0 p‖+‖v 1 p‖
  have bn (z : Slab a b) (t : ℝ) : ‖slice ab z t‖ ≤ ‖z‖ :=
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => z.norm_coe_le_norm _
  refine ⟨C,by dsimp [C]; positivity,fun t ht => ⟨(bn U t).trans (by dsimp [C]; linarith [norm_nonneg (v 0 p),norm_nonneg (v 1 p)]),?_⟩⟩
  intro j
  refine ⟨fun l => slice ab (v j l) t,by change slice ab (v j 0) t=_; rw [init],(bn _ _).trans ?_,?_⟩
  · fin_cases j <;> dsimp [C] <;> linarith [norm_nonneg U,norm_nonneg (v 0 p),norm_nonneg (v 1 p)]
  · intro l hl x s; exact dv j l hl (projIcc a b ab t) x s

private theorem point_surj (x : Space) : ∃ a b, point a b=x := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (x 1)
  refine ⟨a,b,?_⟩; ext i; fin_cases i <;> assumption

private theorem translate_x (x y r : ℝ) : shift 0 r + point x y = point (r+x) y := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]
private theorem translate_y (x y r : ℝ) : shift 1 r + point x y = point x (r+y) := by
  ext i; fin_cases i <;> simp [shift,point,Pi.single_apply]

def HasJets {a b : ℝ} (z : Mode → Trace a b) : Prop :=
  ∀ s (t : Time a b) x y,
    HasDerivAt (fun r => jets z s (t,point r y)) (jets z (0::s) (t,point x y)) x ∧
    HasDerivAt (fun r => jets z s (t,point x r)) (jets z (1::s) (t,point x y)) y

/-- Ordinary coordinate derivatives from the Galerkin output turn into
normalized translation derivatives on the torus, at every torus point. -/
theorem jets_tower {a b : ℝ} (z : Mode → Trace a b) (h : HasJets z) (j : Fin 2) (p : ℕ)
    (s : List (Fin 2)) (c : ℂ) : Tower j p (c • jets z s) := by
  have ne : unitI ≠ 0 := by unfold unitI; apply mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  induction p generalizing s c with
  | zero => trivial
  | succ p ih =>
    refine ⟨(c/unitI) • jets z (j::s),?_,ih (j::s) (c/unitI)⟩
    intro t x r; obtain ⟨x,y,rfl⟩ := point_surj x
    have alg (v : ℂ) : unitI*((c/unitI)*v)=c*v := by field_simp
    fin_cases j
    · change HasDerivAt (fun s' => c*jets z s (t,shift 0 s'+point x y))
        (unitI*((c/unitI)*jets z (0::s) (t,shift 0 r+point x y))) r
      simp only [translate_x,alg]
      simpa only [Function.comp_def,id_eq,one_smul] using (((h s t (r+x) y).1.scomp r ((hasDerivAt_id r).add_const x)).const_mul c)
    · change HasDerivAt (fun s' => c*jets z s (t,shift 1 s'+point x y))
        (unitI*((c/unitI)*jets z (1::s) (t,shift 1 r+point x y))) r
      simp only [translate_y,alg]
      simpa only [Function.comp_def,id_eq,one_smul] using (((h s t x (r+y)).2.scomp r ((hasDerivAt_id r).add_const y)).const_mul c)

theorem rhs_all_bounds {a b : ℝ} (ab : a ≤ b) (A : Fin 2 → Comps → Comps → Slab a b)
    (B : Comps → Comps → Slab a b) (f : Comps → Slab a b) (z : Index → Trace a b)
    (hA : ∀ p j d i l, Tower j p (A d i l)) (hB : ∀ p j i l, Tower j p (B i l))
    (hf : ∀ p j i, Tower j p (f i)) (hz : ∀ i, HasJets (fun k => z (i,k))) :
    let V := fun i => jets (fun k => z (i,k)) []
    let D := fun d i => jets (fun k => z (i,k)) [d]
    ∀ p i, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, PureBound p (slice ab (Rhs A B f V D i) t) C := by
  intro V D p i
  apply bound; intro j
  have J (l : Comps) (s : List (Fin 2)) : Tower j p (jets (fun k => z (l,k)) s) := by
    simpa only [one_smul] using jets_tower (fun k => z (l,k)) (hz l) j p s 1
  exact add j p (sum j p Finset.univ _ (fun l _ => add j p (mul j p (hB p j i l) (J l []))
    (add j p (mul j p (hA p j 0 i l) (J l [0])) (mul j p (hA p j 1 i l) (J l [1]))))) (hf p j i)

#print axioms rhs_all_bounds
end
end Schlafli.SmoothGalerkinLimitRhs