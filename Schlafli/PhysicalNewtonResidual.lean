import Schlafli.NewtonPointJetGauge
import Schlafli.ConcreteNewtonStage

namespace Schlafli.PhysicalNewtonResidual
open Set ParameterVariation ConcreteNewtonStage NewtonPointJetGauge NewtonAlgebraEstimate
open MovingMetricIdentity NewtonPhysicalBounds NewtonTorusSmoothing
open scoped ContDiff BigOperators
noncomputable section

structure Regular (z : State) : Prop where
  u : ContDiff ℝ ∞ z.1
  v : ContDiff ℝ ∞ z.2.1
  w : ContDiff ℝ ∞ z.2.2

theorem Regular.sub {z d : State} (hz : Regular z) (hd : Regular d) : Regular (z-d) :=
  ⟨hz.u.sub hd.u,hz.v.sub hd.v,hz.w.sub hd.w⟩

theorem update_regular (t : ℝ) (v : Raw) : Regular (update t v) :=
  ⟨contDiff_pi.mpr (fun _ => Complex.reCLM.contDiff.comp (lift_smooth _ _)),
   contDiff_pi.mpr (fun _ => Complex.reCLM.contDiff.comp (lift_smooth _ _)),
   Complex.reCLM.contDiff.comp (lift_smooth _ _)⟩

def scalar (z : State) (h : Regular z) : Smooth T := ⟨z.2.2,h.w⟩
def cst (c : ℝ) : Smooth T := ⟨fun _ => c,(contDiff_const : ContDiff ℝ ∞ (fun _ : T => c))⟩
def vec (e : T) : Fin 3 → Smooth T := fun i => cst (e i)

private def directional {n : ℕ} (u : T → Fin n → ℝ) (h : ContDiff ℝ ∞ u)
    (p : T) (i : Fin n) : Smooth T :=
  ⟨fun x => fderiv ℝ u x p i, by
    change ContDiff ℝ ∞ (fun x => fderiv ℝ u x p i)
    have a : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
    exact (contDiff_apply ℝ ℝ i).comp (a.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : T => p)))⟩

def row (z : State) (h : Regular z) (p : T) : Row (Smooth T) :=
  (directional z.1 h.u p,directional z.2.1 h.v p)

def ev (x : T) : Smooth T →+* ℝ :=
  (Pi.evalRingHom (fun _ : T => ℝ) x).comp (smoothRing T).subtype

@[simp] private theorem ev_scalar (z : State) (h : Regular z) (x : T) :
    ev x (scalar z h) = z.2.2 x := rfl
@[simp] private theorem ev_cst (c : ℝ) (x : T) : ev x (cst c) = c := rfl
@[simp] private theorem ev_row (z : State) (h : Regular z) (p x : T) :
    evalRow (ev x) (row z h p) = ThreeNewtonRemainder.rows z.1 z.2.1 x p := rfl

def firstField (s : ℝ) (z d : State) (hz : Regular z) (hd : Regular d) (p q : T) : Smooth T :=
  differential (cst s) (scalar z hz) (scalar d hd) (vec p) (vec q)
    (row z hz p) (row z hz q) (row d hd p) (row d hd q)

def restField (s : ℝ) (z d : State) (hz : Regular z) (hd : Regular d) (p q : T) : Smooth T :=
  rem (cst s) (scalar z hz) (scalar d hd) (vec p) (vec q)
    (row z hz p) (row z hz q) (row d hd p) (row d hd q)

private theorem eval_dot' {n : ℕ} (x : T) (u v : Fin n → Smooth T) :
    ev x (NewtonAlgebraEstimate.dot u v) = ParameterVariation.dot
      (fun i => ev x (u i)) (fun i => ev x (v i)) := by
  simp [NewtonAlgebraEstimate.dot, ParameterVariation.dot]

private theorem eval_first (s : ℝ) (z d : State) (hz : Regular z) (hd : Regular d) (x p q : T) :
    ev x (firstField s z d hz hd p q) =
    ThreeNewtonRemainder.linearized s (z.2.2 x) (d.2.2 x) p q
      (ThreeNewtonRemainder.rows z.1 z.2.1 x p) (ThreeNewtonRemainder.rows z.1 z.2.1 x q)
      (ThreeNewtonRemainder.rows d.1 d.2.1 x p) (ThreeNewtonRemainder.rows d.1 d.2.1 x q) := by
  simp only [firstField,differential,base,first,quad,map_add,map_one,map_mul,eval_dot',
    ThreeNewtonRemainder.linearized,ThreeNewtonRemainder.first,ThreeNewtonRemainder.quad,
    ParameterVariation.finite,ev_cst,ev_scalar,vec]
  simp only [row,ThreeNewtonRemainder.rows]
  dsimp [ev,directional]
  ring

private theorem sub_row (z d : State) (hz : Regular z) (hd : Regular d) (p : T) :
    row (z-d) (hz.sub hd) p = row z hz p - row d hd p := by
  apply Prod.ext
  · funext i
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => z.1 y-d.1 y) x p i = (fderiv ℝ z.1 x p) i - (fderiv ℝ d.1 x p) i
    rw [fderiv_sub (hz.u.differentiable (by simp) x) (hd.u.differentiable (by simp) x)]
    rfl
  · funext i
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => z.2.1 y-d.2.1 y) x p i = (fderiv ℝ z.2.1 x p) i - (fderiv ℝ d.2.1 x p) i
    rw [fderiv_sub (hz.v.differentiable (by simp) x) (hd.v.differentiable (by simp) x)]
    rfl

private theorem dot_sub_l {R : Type*} [CommRing R] {n : ℕ} (a b c : Fin n → R) :
    NewtonAlgebraEstimate.dot (a-b) c = NewtonAlgebraEstimate.dot a c - NewtonAlgebraEstimate.dot b c := by
  simp [NewtonAlgebraEstimate.dot,sub_mul, Finset.sum_sub_distrib]
private theorem dot_sub_r {R : Type*} [CommRing R] {n : ℕ} (a b c : Fin n → R) :
    NewtonAlgebraEstimate.dot a (b-c) = NewtonAlgebraEstimate.dot a b - NewtonAlgebraEstimate.dot a c := by
  simp [NewtonAlgebraEstimate.dot,mul_sub, Finset.sum_sub_distrib]

theorem first_sub (s : ℝ) (z v d : State) (hz : Regular z) (hv : Regular v) (hd : Regular d) (p q : T) :
    firstField s z (v-d) hz (hv.sub hd) p q = firstField s z v hz hv p q - firstField s z d hz hd p q := by
  unfold firstField
  rw [sub_row,sub_row,show scalar (v-d) (hv.sub hd) = scalar v hv - scalar d hd from rfl]
  simp only [differential,first,quad,Prod.fst_sub,Prod.snd_sub,dot_sub_l,dot_sub_r]
  ring

/-- The derivative of the actual metric along the full, extended inverse step,
in the precise form returned by the physical right inverse. -/
def SolvesOn (g : ConcreteNewtonStage.Metric) (r s : ℝ) (D : Set T) (z v : State) : Prop :=
  ∀ x ∈ D, ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
    (fun y => z.1 y+t • v.1 y) (fun y => z.2.1 y+t • v.2.1 y)
    (fun y => z.2.2 y+t*v.2.2 y) x (basis i) (basis j)) (entries g r s z i j x) 0

/-- Exact residual on the original domain after adding the projected correction. -/
theorem exact_on (g : ConcreteNewtonStage.Metric) (r s : ℝ) (D : Set T)
    (z v d : State) (hz : Regular z) (hv : Regular v) (hd : Regular d)
    (solve : SolvesOn g r s D z v) (i j : Fin 3) :
    EqOn (entries g r s (z+d) i j)
      (fun x => (firstField s z (v-d) hz (hv.sub hd) (basis i) (basis j)).val x -
        (restField s z d hz hd (basis i) (basis j)).val x) D := by
  intro x hx
  let p := basis i
  let q := basis j
  have lin := (ThreeNewtonRemainder.actual_variation (hz.u.differentiable (by simp) x)
    (hv.u.differentiable (by simp) x) (hz.v.differentiable (by simp) x)
    (hv.v.differentiable (by simp) x) s z.2.2 v.2.2 p q).unique (solve x hx i j)
  have e := NewtonAlgebraEstimate.eval_actual_defect (ev x) (cst s) (scalar z hz) (scalar d hd)
    (vec p) (vec q) (row z hz p) (row z hz q) (row d hd p) (row d hd q)
    (hz.u.differentiable (by simp) x) (hd.u.differentiable (by simp) x)
    (hz.v.differentiable (by simp) x) (hd.v.differentiable (by simp) x)
    (ev_scalar z hz x) (ev_scalar d hd x) rfl rfl rfl rfl
  change ev x (restField s z d hz hd p q) =
    ThreeParameterMap.reducedMap s (z.1+d.1) (z.2.1+d.2.1) (z.2.2+d.2.2) x p q -
    ThreeParameterMap.reducedMap s z.1 z.2.1 z.2.2 x p q - _ at e
  change entries g r s (z+d) i j x =
    ev x (firstField s z (v-d) hz (hv.sub hd) p q) - ev x (restField s z d hz hd p q)
  rw [first_sub s z v d hz hv hd p q,map_sub,eval_first,lin,eval_first,e]
  change defect g r s (z+d) x p q = defect g r s z x p q - _ - _
  rw [defect_apply,defect_apply]
  change _-ThreeParameterMap.reducedMap s (z.1+d.1) (z.2.1+d.2.1) (z.2.2+d.2.2) x p q = _
  simp only [ev_row,vec,ev_cst]
  ring

private theorem dot_size {A : Type*} [CommRing A] (G : Gauge A)
    {n : ℕ} {u v : Fin n → A} {M H : ℝ} (mp : 0 ≤ M)
    (hu : bound G u M) (hv : bound G v H) :
    G.size (NewtonAlgebraEstimate.dot u v) ≤ n*(M*H) := by
  have add_bound (S : Finset (Fin n)) :
      G.size (∑ i ∈ S, u i*v i) ≤ ∑ _i ∈ S, M*H := by
    induction S using Finset.induction_on with
    | empty => simp [G.zero]
    | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (G.add _ _).trans (add_le_add ((G.mul _ _).trans
        (mul_le_mul (hu i) (hv i) (G.nonneg _) mp)) ih)
  simpa [NewtonAlgebraEstimate.dot] using add_bound Finset.univ

private theorem quad_size {A : Type*} [CommRing A] (G : Gauge A) {s : A}
    {u v : Row A} {S M H : ℝ} (hs : G.size s ≤ S) (mp : 0 ≤ M)
    (hu : rowBound G u M) (hv : rowBound G v H) :
    G.size (quad s u v) ≤ (2+3*S)*(M*H) := by
  have a := dot_size G mp hu.2 hv.2
  have b := dot_size G mp hu.1 hv.1
  norm_num at a b
  apply (G.add _ _).trans
  apply (add_le_add a ((G.mul _ _).trans
    (mul_le_mul hs b (G.nonneg _) ((G.nonneg _).trans hs)))).trans_eq
  ring

def linearCost (S J M : ℝ) :=
  3*J^2+S*(6*J*M+(2+3*S)*M^2)+(J+S*M)*(6*J+2*(2+3*S)*M)
def quadraticCost (S J M D : ℝ) :=
  (J+S*M+S*D)*(2+3*S)+S*(6*J+2*(2+3*S)*M)

/-- The actual differential costs one spatial derivative of its argument,
already included in the row bounds. Its norm is linear in the cutoff tail. -/
theorem differential_bound {A : Type*} [CommRing A] (G : Gauge A)
    {s w b : A} {e f : Fin 3 → A} {p q h t : Row A} {S J M ε : ℝ}
    (hs : G.size s ≤ S) (hj : G.size 1 ≤ J) (hw : G.size w ≤ M)
    (hb : G.size b ≤ ε) (he : bound G e J) (hf : bound G f J)
    (hp : rowBound G p M) (hq : rowBound G q M) (hh : rowBound G h ε) (ht : rowBound G t ε) :
    G.size (differential s w b e f p q h t) ≤ linearCost S J M*ε := by
  have s0 := (G.nonneg _).trans hs
  have j0 := (G.nonneg _).trans hj
  have m0 := (G.nonneg _).trans hw
  have e0 := (G.nonneg _).trans hb
  have de := dot_size G j0 he hf
  have f1 := dot_size G j0 he ht.1
  have f2 := dot_size G e0 hh.1 hf
  have f3 := quad_size G hs e0 hh hq
  have f4 := quad_size G hs m0 hp ht
  have b1 := dot_size G j0 he hq.1
  have b2 := dot_size G m0 hp.1 hf
  have b3 := quad_size G hs m0 hp hq
  norm_num at de f1 f2 b1 b2
  have bas : G.size (base s e f p q) ≤ 6*J*M+(2+3*S)*M^2 := by
    exact ((G.add _ _).trans (add_le_add ((G.add _ _).trans (add_le_add b1 b2)) b3)).trans_eq (by ring)
  have fir : G.size (first s e f p q h t) ≤ (6*J+2*(2+3*S)*M)*ε := by
    exact ((G.add _ _).trans (add_le_add ((G.add _ _).trans
      (add_le_add ((G.add _ _).trans (add_le_add f1 f2)) f3)) f4)).trans_eq (by ring)
  have fac : G.size (1+s*w) ≤ J+S*M := (G.add _ _).trans
    (add_le_add hj ((G.mul _ _).trans (mul_le_mul hs hw (G.nonneg _) s0)))
  have coef : G.size (NewtonAlgebraEstimate.dot e f+s*base s e f p q) ≤
      3*(J*J)+S*(6*J*M+(2+3*S)*M^2) := (G.add _ _).trans
    (add_le_add de ((G.mul _ _).trans (mul_le_mul hs bas (G.nonneg _) s0)))
  apply (G.add _ _).trans
  apply (add_le_add ((G.mul _ _).trans (mul_le_mul hb coef (G.nonneg _) e0))
    ((G.mul _ _).trans (mul_le_mul fac fir (G.nonneg _) (add_nonneg j0 (mul_nonneg s0 m0))))).trans_eq
  unfold linearCost
  ring

def boundedState (k : ℕ) (x : T) (z : State) (hz : Regular z) (M : ℝ) : Prop :=
  (gauge k x).size (scalar z hz) ≤ M ∧ ∀ i, rowBound (gauge k x) (row z hz (basis i)) M

theorem cst_size (k : ℕ) (x : T) (c : ℝ) : (gauge k x).size (cst c) = constant k*|c| := by
  change constant k*(∑ n ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ n (fun _ : T => c) x‖) = _
  rw [Finset.sum_eq_single 0]
  · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  · intro b hb hn
    rw [iteratedFDeriv_const_of_ne hn]; simp
  · simp

private theorem cst_unit (k : ℕ) (x : T) : (gauge k x).size 1 ≤ constant k := by
  change (gauge k x).size (cst 1) ≤ _
  simp [cst_size]

private theorem basis_size (k : ℕ) (x : T) (i : Fin 3) :
    bound (gauge k x) (vec (basis i)) (constant k) := by
  intro j
  unfold vec
  rw [cst_size]
  unfold basis
  by_cases h : i=j
  · simp [Matrix.one_apply,h]
  · simp [Matrix.one_apply,h,zero_le_one.trans (positive k)]

private theorem entry_le_size (m k : ℕ) (hm : m≤k) (x : T) (f : Smooth T) :
    ‖iteratedFDeriv ℝ m f.val x‖ ≤ (gauge k x).size f := by
  exact (entry hm f x).trans (le_mul_of_one_le_left (nonneg k x _) (positive k))

/-- Every true physical derivative through order k of the next residual,
on the same open set used for the linear solve. The full correction is
inspected only through its discarded part. -/
theorem step_jets (g : ConcreteNewtonStage.Metric) (r s θ : ℝ) {D : Set T} (op : IsOpen D)
    (z v : State) (a : Raw) (hz : Regular z) (hv : Regular v) (k : ℕ) (M δ cap ε : ℝ)
    (solve : SolvesOn g r s D z v) (lim : δ ≤ cap)
    (background : ∀ x ∈ D, boundedState k x z hz M)
    (retained : ∀ x ∈ D, boundedState k x (update θ a) (update_regular θ a) δ)
    (discarded : ∀ x ∈ D, boundedState k x (v-update θ a) (hv.sub (update_regular θ a)) ε)
    (m : ℕ) (hm : m ≤ k) (x : T) (hx : x ∈ D) (i j : Fin 3) :
    ‖iteratedFDeriv ℝ m (entries g r s (z+update θ a) i j) x‖ ≤
      linearCost (constant k*|s|) (constant k) M*ε +
      quadraticCost (constant k*|s|) (constant k) M cap*δ^2 := by
  let d := update θ a
  let hd := update_regular θ a
  let he := hv.sub hd
  let p := basis i
  let q := basis j
  let L := firstField s z (v-d) hz he p q
  let Q := restField s z d hz hd p q
  have eq := exact_on g r s D z v d hz hv hd solve i j
  have localEq : entries g r s (z+d) i j =ᶠ[nhdsWithin x Set.univ] (L.val + -Q.val) := by
    rw [nhdsWithin_univ]
    filter_upwards [op.mem_nhds hx] with y hy
    exact (eq hy).trans (by rfl)
  have ed := localEq.iteratedFDerivWithin_eq (𝕜:=ℝ) ((eq hx).trans (by rfl)) m
  simp only [iteratedFDerivWithin_univ] at ed
  rw [ed]
  have hl : ContDiff ℝ (m:ℕ) L.val := ContDiff.of_le (n:=∞) L.2 (WithTop.coe_le_coe.mpr le_top)
  have hq : ContDiff ℝ (m:ℕ) Q.val := ContDiff.of_le (n:=∞) Q.2 (WithTop.coe_le_coe.mpr le_top)
  have hn : ContDiffAt ℝ (m:ℕ) (-Q.val) x := hq.neg.contDiffAt
  rw [iteratedFDeriv_add_apply hl.contDiffAt hn, iteratedFDeriv_neg_apply]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  have hs := (cst_size k x s).le
  have b := background x hx
  have u := retained x hx
  have t := discarded x hx
  exact add_le_add ((entry_le_size m k hm x L).trans (differential_bound (gauge k x)
    hs (cst_unit k x) b.1 t.1 (basis_size k x i) (basis_size k x j) (b.2 i) (b.2 j) (t.2 i) (t.2 j)))
    (physical_remainder k x hs (cst_unit k x) b.1 u.1 lim (basis_size k x i) (basis_size k x j)
      (b.2 i) (b.2 j) (u.2 i) (u.2 j) m hm)

private theorem multi_dir {n : ℕ} (f : T → Fin n → ℝ) (h : ContDiff ℝ ∞ f)
    (i j k) (x : T) :
    ‖iteratedFDeriv ℝ k (directional f h (basis i) j).val x‖ ≤
      ‖iteratedFDeriv ℝ (k+1) (fun y => f y j) x‖ := by
  let e : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let F : T → ℝ := e ∘ f
  have reg : ContDiff ℝ ∞ F := e.contDiff.comp h
  have reg' : ContDiff ℝ ∞ (fderiv ℝ F) := reg.fderiv_right (by simp)
  have eq : (directional f h (basis i) j).val = fun y => fderiv ℝ F y (basis i) := by
    funext y
    have ff := (e.hasFDerivAt.comp y (h.differentiable (by simp) y).hasFDerivAt).fderiv
    exact (congrArg (fun a : T →L[ℝ] ℝ => a (basis i)) ff).symm
  have b : ‖basis i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    by_cases e : i=l <;> simp [basis,Matrix.one_apply,e]
  rw [eq]
  have bd := norm_iteratedFDeriv_clm_apply_const (c:=basis i) (x:=x) reg'.contDiffAt
    (WithTop.coe_le_coe.mpr (le_top : (k:ℕ∞) ≤ ⊤))
  rw [norm_iteratedFDeriv_fderiv] at bd
  exact bd.trans (mul_le_of_le_one_left (norm_nonneg _) b)

def jetFactor (k : ℕ) := constant k*((k:ℝ)+1)

private theorem sum_size (k : ℕ) (x : T) (f : Smooth T) (M : ℝ)
    (b : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f.val x‖ ≤ M) :
    (gauge k x).size f ≤ jetFactor k * M := by
  change constant k*(∑ j ∈ Finset.range (k+1), _) ≤ _
  have q : (∑ j ∈ Finset.range (k+1), ‖iteratedFDeriv ℝ j f.val x‖) ≤
      ∑ _j ∈ Finset.range (k+1), M :=
    Finset.sum_le_sum (fun j hj => b j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  apply (mul_le_mul_of_nonneg_left q (zero_le_one.trans (positive k))).trans
  simp [jetFactor,mul_assoc]

/-- Direct input from the six scalar reconstruction and tail estimates: for
the five map entries only derivatives 1 through k+1 are used; the scalar
factor uses derivatives 0 through k. -/
theorem bounded_of_components (k : ℕ) (x : T) (z : State) (hz : Regular z) (M : ℝ)
    (w : ∀ j ≤ k, ‖iteratedFDeriv ℝ j z.2.2 x‖ ≤ M)
    (u : ∀ j ≤ k, ∀ i, ‖iteratedFDeriv ℝ (j+1) (fun y => z.1 y i) x‖ ≤ M)
    (v : ∀ j ≤ k, ∀ i, ‖iteratedFDeriv ℝ (j+1) (fun y => z.2.1 y i) x‖ ≤ M) :
    boundedState k x z hz (jetFactor k*M) := by
  refine ⟨sum_size k x _ M w,fun i => ⟨fun l => ?_,fun l => ?_⟩⟩
  · exact sum_size k x _ M (fun j hj => (multi_dir z.1 hz.u i l j x).trans (u j hj l))
  · exact sum_size k x _ M (fun j hj => (multi_dir z.2.1 hz.v i l j x).trans (v j hj l))

/-- Read the *same* unprojected, periodically extended solution from which
the Fourier update is computed. -/
def full (a : Raw) : State :=
  (fun x i => (a.1 i (descend x)).re,fun x i => (a.2.1 i (descend x)).re,
    fun x => (a.2.2 (descend x)).re)

def tail (θ : ℝ) (a : Raw) : Raw :=
  (fun i => a.1 i-NewtonTorusSmoothing.smooth θ (a.1 i),
   fun i => a.2.1 i-NewtonTorusSmoothing.smooth θ (a.2.1 i),
   a.2.2-NewtonTorusSmoothing.smooth θ a.2.2)

theorem full_tail (θ : ℝ) (a : Raw) : full (tail θ a) = full a-update θ a := by
  rfl

/-- Being a right inverse on the ball is preserved by the extension: only
the values of the physical correction on that open set are matched. -/
theorem solves_of_extension (g : ConcreteNewtonStage.Metric) (r s : ℝ) {D : Set T}
    (op : IsOpen D) (z v : State) (a : Raw)
    (agrees : ∀ x ∈ D, (full a).1 x = v.1 x ∧ (full a).2.1 x = v.2.1 x ∧ (full a).2.2 x = v.2.2 x)
    (physical : ∀ x ∈ D, ∀ p q : T, HasDerivAt (fun t : ℝ => ThreeParameterMap.reducedMap s
      (fun y => z.1 y+t • v.1 y) (fun y => z.2.1 y+t • v.2.1 y) (fun y => z.2.2 y+t*v.2.2 y) x p q)
      (∑ i, ∑ j, entries g r s z i j x * p i * q j) 0) :
    SolvesOn g r s D z (full a) := by
  intro x hx i j
  have h := physical x hx (basis i) (basis j)
  have m : (∑ k, ∑ l, entries g r s z k l x * basis i k * basis j l) = entries g r s z i j x := by
    classical simp [basis,Matrix.one_apply, mul_ite,ite_mul]
  rw [m] at h
  apply h.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  have uu : (fun y => z.1 y+t • (full a).1 y) =ᶠ[nhds x] (fun y => z.1 y+t • v.1 y) := by
    filter_upwards [op.mem_nhds hx] with y hy
    rw [(agrees y hy).1]
  have vv : (fun y => z.2.1 y+t • (full a).2.1 y) =ᶠ[nhds x] (fun y => z.2.1 y+t • v.2.1 y) := by
    filter_upwards [op.mem_nhds hx] with y hy
    rw [(agrees y hy).2.1]
  simp only [ThreeParameterMap.reducedMap,uu.fderiv_eq,vv.fderiv_eq,(agrees x hx).2.2]

theorem Regular.add {z d : State} (hz : Regular z) (hd : Regular d) : Regular (z+d) :=
  ⟨hz.u.add hd.u,hz.v.add hd.v,hz.w.add hd.w⟩

theorem orbit_regular (g : ConcreteNewtonStage.Metric) (r s : ℝ) (θ : ℕ → ℝ)
    (solver : State → Data → Raw) (seed : State) (hs : Regular seed) (n : ℕ) :
    Regular (orbit g r s θ solver seed n) := by
  induction n with
  | zero => exact hs
  | succ n h => exact h.add (update_regular _ _)

/-- The estimate in the actual recursive orbit. The tail is the Fourier
field a − Sθa of this same raw solver output. -/
theorem orbit_step (g : ConcreteNewtonStage.Metric) (r s : ℝ) (θ : ℕ → ℝ)
    (solver : State → Data → Raw) (seed : State) (hs : Regular seed) (n : ℕ)
    {D : Set T} (op : IsOpen D) (k : ℕ) (M δ cap ε : ℝ) :
    let z := orbit g r s θ solver seed n
    let a := rawStep g r s θ solver seed n
    let hz := orbit_regular g r s θ solver seed hs n
    let hd := update_regular (θ n) a
    ∀ hv : Regular (full a), SolvesOn g r s D z (full a) → δ≤cap →
    (∀ x ∈ D, boundedState k x z hz M) →
    (∀ x ∈ D, boundedState k x (update (θ n) a) hd δ) →
    (∀ x ∈ D, boundedState k x (full (tail (θ n) a)) ((full_tail (θ n) a) ▸ hv.sub hd) ε) →
    ∀ m ≤ k, ∀ x ∈ D, ∀ i j, ‖iteratedFDeriv ℝ m
      (entries g r s (orbit g r s θ solver seed (n+1)) i j) x‖ ≤
      linearCost (constant k*|s|) (constant k) M*ε +
      quadraticCost (constant k*|s|) (constant k) M cap*δ^2 := by
  dsimp only
  intro hv sol lim bg cut tl
  exact step_jets g r s _ op _ _ _ _ hv k M δ cap ε sol lim bg cut tl

#print axioms solves_of_extension
#print axioms orbit_step
#print axioms bounded_of_components
#print axioms differential_bound
#print axioms step_jets
#print axioms exact_on
end
end Schlafli.PhysicalNewtonResidual
