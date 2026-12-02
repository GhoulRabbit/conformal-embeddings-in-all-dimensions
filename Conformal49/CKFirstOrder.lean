import Conformal49.CKNormalForm
import Conformal49.AnalyticMetricConstraints

/-! The application of the first-order Cauchy--Kovalevskaya theorem in the
four-dimensional manuscript. The independent unknowns are the ten positions,
their thirty spatial derivatives and their ten velocities. -/
namespace Conformal49.CKFirstOrder
noncomputable section
open Set Filter Schlafli.DirectionalJetWords
open AnalyticMetricConstraints (Space Domain timeAxis spaceAxis)
open CKNormalForm (I A Jet rows)
open scoped ContDiff Topology
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

abbrev Components := Fin 10 → ℝ
abbrev State := Components × ((A → Components) × Components)
abbrev Args := Domain × (State × (A → State))
abbrev Metric := I → I → Domain → ℝ
abbrev Fields := Fin 10 → Domain → ℝ

def axis : I → Domain := Fin.lastCases timeAxis spaceAxis
def slope (w : State) : I → Components := Fin.lastCases w.2.2 w.2.1

/-- Construct all the jets needed by the ten equations, using only the
state and its first spatial derivatives. Metric derivatives are prescribed. -/
def jet (g : Metric) (q : Args) : Jet ℝ where
  u := q.2.1.1 9
  du i := slope q.2.1 i 9
  ddu a i := slope (q.2.2 a) i 9
  dF i k := slope q.2.1 i k.castSucc
  ddF a i k := slope (q.2.2 a) i k.castSucc
  g i j := g i j q.1
  dg i j k := dir (axis k) (g i j) q.1
  ddg i j k l := dir (axis k) (dir (axis l) (g i j)) q.1

def evolution (g : Metric) (q : Args) : State :=
  (q.2.1.2.2, (fun a => (q.2.2 a).2.2, CKNormalForm.solve (jet g q)))

private theorem analytic_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (v : E) {z : E}
    (h : AnalyticAt ℝ f z) : AnalyticAt ℝ (dir v f) z :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

private theorem leftA {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → X × Y} {x : E} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (f y).1) x :=
  ((ContinuousLinearMap.fst ℝ X Y).analyticAt (f x)).comp h

private theorem rightA {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → X × Y} {x : E} (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (f y).2) x :=
  ((ContinuousLinearMap.snd ℝ X Y).analyticAt (f x)).comp h

private theorem analytic_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → State} {x : E} (h : AnalyticAt ℝ w x) (i : I) (k : Fin 10) :
    AnalyticAt ℝ (fun y => slope (w y) i k) x := by
  induction i using Fin.lastCases with
  | last =>
    simpa only [slope, Fin.lastCases_last] using analyticAt_pi_iff.mp (rightA (rightA h)) k
  | cast a =>
    simpa [slope] using analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (leftA (rightA h)) a) k

/-- The entire first-order right-hand side is jointly analytic in the four
independent variables, all fifty values, and their three spatial derivatives. -/
theorem evolution_analytic (g : Metric) (q : Args)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) q.1)
    (hd : (rows (jet g q)).det ≠ 0) : AnalyticAt ℝ (evolution g) q := by
  have hI : AnalyticAt ℝ (id : Args → Args) q := analyticAt_id
  have hw := leftA (rightA hI)
  have hD (a : A) := analyticAt_pi_iff.mp (rightA (rightA hI)) a
  have acc : AnalyticAt ℝ (fun u => CKNormalForm.solve (jet g u)) q := by
    apply CKNormalForm.solve_analytic
    · exact analyticAt_pi_iff.mp (leftA hw) 9
    · exact fun i => analytic_slope hw i 9
    · exact fun a i => analytic_slope (hD a) i 9
    · exact fun i k => analytic_slope hw i k.castSucc
    · exact fun a i k => analytic_slope (hD a) i k.castSucc
    · exact fun i j => (hg i j).comp (leftA hI)
    · exact fun i j k => (analytic_direction _ (axis k) (hg i j)).comp (leftA hI)
    · exact fun i j k l =>
        (analytic_direction _ (axis k) (analytic_direction _ (axis l) (hg i j))).comp (leftA hI)
    · exact hd
  exact (rightA (rightA hw)).prod ((analyticAt_pi_iff.mpr (fun a => rightA (rightA (hD a)))).prod acc)

def packed (u : Fields) (p : A → Fields) (v : Fields) (z : Domain) : State :=
  (fun k => u k z, (fun a k => p a k z, fun k => v k z))

def derivative (b : Domain) (u : Fields) : Fields := fun k => dir b (u k)

def packedDerivative (b : Domain) (u : Fields) (p : A → Fields) (v : Fields)
    (z : Domain) : State :=
  packed (derivative b u) (fun a => derivative b (p a)) (derivative b v) z

def args (u : Fields) (p : A → Fields) (v : Fields) (z : Domain) : Args :=
  (z, (packed u p v z, fun a => packedDerivative (spaceAxis a) u p v z))

/-- Tangential differentiation of the prescribed initial trace agrees with
the ambient derivative along the same spatial direction. -/
private theorem trace_direction {S : Set Space} (hS : IsOpen S) {f : Domain → ℝ}
    {f₀ : Space → ℝ} (h : EqOn (fun y => f (y,0)) f₀ S)
    {x : Space} (hx : x ∈ S) (hf : DifferentiableAt ℝ f (x,0)) (a : A) :
    dir (spaceAxis a) f (x,0) = dir (Pi.single a 1) f₀ x := by
  have comp := hf.hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const (𝕜:=ℝ) (0 : ℝ) x))
  calc
    _ = dir (Pi.single a 1) (fun y => f (y,0)) x := by
      change fderiv ℝ f (x,0) (spaceAxis a) =
        fderiv ℝ (f ∘ fun y : Space => (id y,(0 : ℝ))) x (Pi.single a 1)
      rw [comp.fderiv]
      rfl
    _ = _ := dir_congr hS h _ hx

/-- Any smooth solution of the fifty first-order equations with the prescribed
initial position and gradients gives a solution of the original ten second-order
equations, with actual space-time Fréchet derivatives on the same cylinder. -/
theorem second_order_of_first {S : Set Space} {T : Set ℝ} (hS : IsOpen S) (hT : IsOpen T)
    (hc : IsPreconnected T) (ht₀ : 0 ∈ T) (g : Metric) (u : Fields) (p : A → Fields)
    (v : Fields) (u₀ : Fin 10 → Space → ℝ)
    (hu : ∀ k, ContDiffOn ℝ ∞ (u k) (S ×ˢ T))
    (hp : ∀ a k, ContDiffOn ℝ ∞ (p a k) (S ×ˢ T))
    (pos : ∀ k x, x ∈ S → u k (x,0) = u₀ k x)
    (grad : ∀ a k x, x ∈ S → p a k (x,0) = dir (Pi.single a 1) (u₀ k) x)
    (eqn : ∀ z ∈ S ×ˢ T, packedDerivative timeAxis u p v z = evolution g (args u p v z)) :
    let trueP := fun a => derivative (spaceAxis a) u
    let trueV := derivative timeAxis u
    (∀ a k, EqOn (p a k) (trueP a k) (S ×ˢ T)) ∧
    (∀ k, EqOn (v k) (trueV k) (S ×ˢ T)) ∧
    ∀ z ∈ S ×ˢ T, (rows (jet g (args u p v z))).det ≠ 0 →
      (rows (jet g (args u trueP trueV z))).mulVec
      (fun k => derivative timeAxis trueV k z) = CKNormalForm.rhs (jet g (args u trueP trueV z)) := by
  let Ω := S ×ˢ T
  have ho : IsOpen Ω := hS.prod hT
  have timeEq (k : Fin 10) : EqOn (dir timeAxis (u k)) (v k) Ω :=
    fun z hz => congrArg (fun w : State => w.1 k) (eqn z hz)
  have spEq (a : A) (k : Fin 10) : EqOn (p a k) (dir (spaceAxis a) (u k)) Ω := by
    have d := dir_smooth ho (hu k) (spaceAxis a)
    have zero := AnalyticMetricConstraints.integrate_time (S:=S) hT hc ht₀
      (f:=fun z => p a k z - dir (spaceAxis a) (u k) z)
      (fun z hz => (((hp a k).sub d).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
      (fun x hx => sub_eq_zero.mpr ((grad a k x hx).trans
        (trace_direction hS (fun y hy => pos k y hy) hx
          (((hu k).contDiffAt (ho.mem_nhds ⟨hx,ht₀⟩)).differentiableAt (by simp)) a).symm))
      (by
        intro z hz
        have rate : dir timeAxis (p a k) z = dir (spaceAxis a) (v k) z :=
          congrArg (fun w : State => w.2.1 a k) (eqn z hz)
        have rhs := dir_congr ho (timeEq k) (spaceAxis a) hz
        change (fderiv ℝ (fun z => p a k z - dir (spaceAxis a) (u k) z) z) timeAxis = 0
        rw [fderiv_sub (((hp a k).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
          ((d.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)), ContinuousLinearMap.sub_apply]
        change dir timeAxis (p a k) z - dir timeAxis (dir (spaceAxis a) (u k)) z = 0
        rw [rate,swap ((hu k).contDiffAt (ho.mem_nhds hz)) timeAxis (spaceAxis a),rhs,sub_self])
    exact fun _ hz => sub_eq_zero.mp (zero hz)
  refine ⟨spEq,fun k _ hz => (timeEq k hz).symm,?_⟩
  intro z hz regular
  let trueP := fun a => derivative (spaceAxis a) u
  let trueV := derivative timeAxis u
  have same : args u p v z = args u trueP trueV z := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Prod.ext
    · refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact funext fun a => funext fun k => spEq a k hz
      · exact funext fun k => (timeEq k hz).symm
    · apply funext
      intro a
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact funext fun b => funext fun k => dir_congr ho (spEq b k) (spaceAxis a) hz
      · exact funext fun k => (dir_congr ho (timeEq k) (spaceAxis a) hz).symm
  have accel (k : Fin 10) : dir timeAxis (v k) z = CKNormalForm.solve (jet g (args u p v z)) k :=
    congrArg (fun w : State => w.2.2 k) (eqn z hz)
  have dtt : (fun k => derivative timeAxis trueV k z) = CKNormalForm.solve (jet g (args u p v z)) :=
    funext fun k => (dir_congr ho (timeEq k) timeAxis hz).trans (accel k)
  change (rows (jet g (args u trueP trueV z))).mulVec _ = CKNormalForm.rhs (jet g (args u trueP trueV z))
  rw [← same,dtt]
  exact CKNormalForm.solve_equations _ regular

private theorem det_analytic (g : Metric) (q : Args) (hg : ∀ i j, AnalyticAt ℝ (g i j) q.1) :
    AnalyticAt ℝ (fun p => (rows (jet g p)).det) q := by
  have hI : AnalyticAt ℝ (id : Args → Args) q := analyticAt_id
  have hw := leftA (rightA hI)
  have hD (a : A) := analyticAt_pi_iff.mp (rightA (rightA hI)) a
  have ent (i j : Fin 10) : AnalyticAt ℝ (fun p => rows (jet g p) i j) q := by
    unfold rows
    split <;> split
    · exact analytic_slope hw _ _
    · exact analyticAt_const
    · exact analytic_slope (hD _) _ _
    · exact (analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_pi_iff.mp (leftA hw) 9))).mul
        ((hg _ _).comp (leftA hI))
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_sum _ (fun s _ => analyticAt_const.mul
    (Finset.analyticAt_prod _ (fun i _ => ent (s i) i)))

def partState {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) (w : E → State) (x : E) : State :=
  (fun k => dir b (fun y => (w y).1 k) x,
    (fun a k => dir b (fun y => (w y).2.1 a k) x,
     fun k => dir b (fun y => (w y).2.2 k) x))

private theorem partState_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : E) {w : E → State} {x : E} (h : AnalyticAt ℝ w x) :
    AnalyticAt ℝ (partState b w) x := by
  exact (analyticAt_pi_iff.mpr (fun k => analytic_direction _ b (analyticAt_pi_iff.mp (leftA h) k))).prod
    ((analyticAt_pi_iff.mpr (fun a => analyticAt_pi_iff.mpr (fun k =>
      analytic_direction _ b (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (leftA (rightA h)) a) k)))).prod
      (analyticAt_pi_iff.mpr (fun k => analytic_direction _ b (analyticAt_pi_iff.mp (rightA (rightA h)) k))))

def initialPoint (w₀ : Space → State) (x : Space) : Args :=
  ((x,0), (w₀ x,fun a => partState (Pi.single a 1) w₀ x))

def statePoint (w : Domain → State) (z : Domain) : Args :=
  (z, (w z,fun a => partState (spaceAxis a) w z))

/-- The classical first-order CK existence statement in dimension three plus time,
with fifty unknown scalar functions and a fully nonlinear analytic right-hand side.
No part of the embedding problem occurs in this hypothesis. -/
def FirstOrderCK : Prop :=
  ∀ (R : Args → State) (w₀ : Space → State) (x : Space),
    AnalyticAt ℝ w₀ x → AnalyticAt ℝ R (initialPoint w₀ x) →
    ∃ (S : Set Space) (T : Set ℝ) (w : Domain → State),
      IsOpen S ∧ x ∈ S ∧ IsOpen T ∧ 0 ∈ T ∧ IsPreconnected T ∧
      AnalyticOnNhd ℝ w (S ×ˢ T) ∧ (∀ y ∈ S, w (y,0) = w₀ y) ∧
      ∀ z ∈ S ×ˢ T, partState timeAxis w z = R (statePoint w z)

def initialState (u₀ v₀ : Fin 10 → Space → ℝ) (x : Space) : State :=
  (fun k => u₀ k x,(fun a k => dir (Pi.single a 1) (u₀ k) x,fun k => v₀ k x))

private theorem statePoint_trace {S : Set Space} (hS : IsOpen S) {x : Space} (hx : x ∈ S)
    {w : Domain → State} {w₀ : Space → State} (hw : AnalyticAt ℝ w (x,0))
    (init : ∀ y ∈ S, w (y,0) = w₀ y) : statePoint w (x,0) = initialPoint w₀ x := by
  refine Prod.ext rfl (Prod.ext (init x hx) ?_)
  apply funext
  intro a
  have scalar (l : State → ℝ) (hl : AnalyticAt ℝ (fun z => l (w z)) (x,0)) :=
    trace_direction (f:=fun z => l (w z)) (f₀:=fun y => l (w₀ y)) hS
      (fun y hy => congrArg l (init y hy)) hx hl.differentiableAt a
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact funext fun k => scalar (fun b => b.1 k) (analyticAt_pi_iff.mp (leftA hw) k)
  · exact funext fun j => funext fun k => scalar (fun b => b.2.1 j k)
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (leftA (rightA hw)) j) k)
  · exact funext fun k => scalar (fun b => b.2.2 k)
      (analyticAt_pi_iff.mp (rightA (rightA hw)) k)

def determinant (g : Metric) (q : Args) := (rows (jet g q)).det

def HasLocalEvolution (g : Metric) (u₀ v₀ : Fin 10 → Space → ℝ) (x : Space) : Prop :=
  ∃ (O : Set Domain) (u : Fields), IsOpen O ∧ (x,0) ∈ O ∧
      (∀ k, AnalyticOnNhd ℝ (u k) O) ∧
      (∀ y, (y,0) ∈ O → ∀ k, u k (y,0) = u₀ k y ∧ derivative timeAxis u k (y,0) = v₀ k y) ∧
      ∀ z ∈ O, let j := jet g (args u (fun a => derivative (spaceAxis a) u) (derivative timeAxis u) z)
        (rows j).mulVec (fun k => derivative timeAxis (derivative timeAxis u) k z) = CKNormalForm.rhs j

private theorem regular_near (g : Metric) (w : Domain → State) (z : Domain)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) z) (hw : AnalyticAt ℝ w z)
    (hn : determinant g (statePoint w z) ≠ 0) :
    ∀ᶠ y in 𝓝 z, determinant g (statePoint w y) ≠ 0 := by
  have argA : AnalyticAt ℝ (statePoint w) z :=
    analyticAt_id.prod (hw.prod (analyticAt_pi_iff.mpr (fun a => partState_analytic (spaceAxis a) hw)))
  have detA : AnalyticAt ℝ (determinant g) (statePoint w z) := det_analytic g (statePoint w z) hg
  exact (detA.comp argA).continuousAt.eventually_ne hn

private theorem use_state (g : Metric) (u₀ v₀ : Fin 10 → Space → ℝ) (x : Space)
    (S : Set Space) (T : Set ℝ) (w : Domain → State)
    (hS : IsOpen S) (hx : x ∈ S) (hT : IsOpen T) (ht : 0 ∈ T) (hc : IsPreconnected T)
    (hw : AnalyticOnNhd ℝ w (S ×ˢ T)) (init : ∀ y ∈ S, w (y,0) = initialState u₀ v₀ y)
    (ode : ∀ z ∈ S ×ˢ T, partState timeAxis w z = evolution g (statePoint w z))
    (nonzero : ∀ᶠ z in 𝓝 (x,(0:ℝ)), determinant g (statePoint w z) ≠ 0) :
    HasLocalEvolution g u₀ v₀ x := by
  have hz : (x, (0:ℝ)) ∈ S ×ˢ T := ⟨hx,ht⟩
  let u : Fields := fun k z => (w z).1 k
  let p : A → Fields := fun a k z => (w z).2.1 a k
  let v : Fields := fun k z => (w z).2.2 k
  have hU (k) : AnalyticOnNhd ℝ (u k) (S ×ˢ T) :=
    fun z h => analyticAt_pi_iff.mp (leftA (hw z h)) k
  have hP (a k) : AnalyticOnNhd ℝ (p a k) (S ×ˢ T) :=
    fun z h => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (leftA (rightA (hw z h))) a) k
  have pos (k y) (hy : y ∈ S) : u k (y,0) = u₀ k y :=
    congrArg (fun b : State => b.1 k) (init y hy)
  have args_match (z : Domain) : args u p v z = statePoint w z := rfl
  have eqn (z : Domain) (hz' : z ∈ S ×ˢ T) :
      packedDerivative timeAxis u p v z = evolution g (args u p v z) := by
    rw [args_match]
    exact ode z hz'
  obtain ⟨_,vel,sol⟩ := second_order_of_first hS hT hc ht g u p v u₀
    (fun k => (hU k).contDiffOn_of_completeSpace)
    (fun a k => (hP a k).contDiffOn_of_completeSpace) pos
    (fun a k y hy => congrArg (fun b : State => b.2.1 a k) (init y hy)) eqn
  obtain ⟨O,sub,op,center⟩ := mem_nhds_iff.mp
    (inter_mem ((hS.prod hT).mem_nhds hz) nonzero)
  refine ⟨O,u,op,center,fun k z h => hU k z (sub h).1,?_,?_⟩
  · intro y hy k
    have hin := (sub hy).1
    exact ⟨pos k y hin.1,(vel k hin).symm.trans (congrArg (fun b : State => b.2.2 k) (init y hin.1))⟩
  · intro z h
    apply sol z (sub h).1
    rw [args_match]
    exact (sub h).2

/-- Application of the classical first-order existence theorem to the ten
geometric equations. The central determinant is the only noncharacteristic
condition. The solution, both Cauchy traces and all equations live on one
open neighborhood. The CK theorem itself is an explicit parameter. -/
theorem local_evolution_of_CK (ck : FirstOrderCK) (g : Metric) (u₀ v₀ : Fin 10 → Space → ℝ)
    (x : Space) (hu₀ : ∀ k, AnalyticAt ℝ (u₀ k) x) (hv₀ : ∀ k, AnalyticAt ℝ (v₀ k) x)
    (hg : ∀ i j, AnalyticAt ℝ (g i j) (x,0))
    (regular : determinant g (initialPoint (initialState u₀ v₀) x) ≠ 0) :
    HasLocalEvolution g u₀ v₀ x := by
  have hw₀ : AnalyticAt ℝ (initialState u₀ v₀) x :=
    (analyticAt_pi_iff.mpr hu₀).prod
      ((analyticAt_pi_iff.mpr (fun a => analyticAt_pi_iff.mpr (fun k =>
        analytic_direction _ (Pi.single a 1) (hu₀ k)))).prod (analyticAt_pi_iff.mpr hv₀))
  let q := initialPoint (initialState u₀ v₀) x
  have hq : determinant g q ≠ 0 := regular
  have rightHand := evolution_analytic g q hg hq
  obtain ⟨S,T,w,hS,hx,hT,ht,hc,hw,init,ode⟩ := ck (evolution g) (initialState u₀ v₀) x hw₀ rightHand
  have hcenter := hw (x,0) ⟨hx,ht⟩
  have match0 := statePoint_trace hS hx hcenter init
  have reg0 : determinant g (statePoint w (x,0)) ≠ 0 := by rw [match0]; exact regular
  exact use_state g u₀ v₀ x S T w hS hx hT ht hc hw init ode (regular_near g w (x,0) hg hcenter reg0)

end
end Conformal49.CKFirstOrder
