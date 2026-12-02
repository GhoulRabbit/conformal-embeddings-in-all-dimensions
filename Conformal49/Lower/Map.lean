import Conformal49.Lower.Jets
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Section 6. The polynomial jet map for a weighted Gram matrix, including
the identification with derivatives of arbitrary smooth maps on an open set. -/
namespace Conformal49.Sharpness
open Set Filter DirectionalJetWords
open scoped ContDiff Topology BigOperators
noncomputable section
abbrev Lists := List (Fin 4)
abbrev InIx := (Fin 8 × J 33) ⊕ J 32
abbrev OutIx := Fin 10 × J 32
abbrev Inputs := InIx → ℝ
abbrev Outputs := OutIx → ℝ

def ixL : Fin 10 → Fin 4 := ![0,1,2,3,0,0,0,1,1,2]
def ixR : Fin 10 → Fin 4 := ![0,1,2,3,1,2,3,2,3,3]

def getJ {k : ℕ} (v : J k → ℝ) (s : Lists) := if h : s.length ≤ k then v (index s h) else 0

def derivatives {k : ℕ} (f : E → ℝ) (x : E) : J k → ℝ := fun u => W (letters u) f x
theorem get_derivatives {k : ℕ} {U : Set E} (op : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) (s : Lists) (hs : s.length ≤ k) :
    getJ (derivatives (k:=k) f x) s = W s f x := by
  simp only [getJ,dif_pos hs,derivatives]
  exact (perm op hf ((perm_index s hs).map e) hx).symm

/-- Apply the product rule in order, starting at the innermost derivative. -/
def triple : Lists → (Lists → ℝ) → (Lists → ℝ) → (Lists → ℝ) → Lists → Lists → Lists → ℝ
  | [], A, B, C, u, v, w => A u * B v * C w
  | d::s, A, B, C, u, v, w =>
    triple s A B C (d::u) v w + triple s A B C u (d::v) w + triple s A B C u v (d::w)

private theorem W_add {U : Set E} (op : IsOpen U) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (s : Lists) :
    EqOn (W s (fun x => f x + g x)) (fun x => W s f x + W s g x) U := by
  induction s with
  | nil => exact fun _ _ => rfl
  | cons d s ih =>
    intro x hx
    change dir (e d) (W s (fun y => f y + g y)) x = _
    rw [dir_congr op ih _ hx]
    have A : DifferentiableAt ℝ (W s f) x := ((word_smooth op hf _).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have B : DifferentiableAt ℝ (W s g) x := ((word_smooth op hg _).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y => W s f y + W s g y) x (e d) = _
    rw [(A.hasFDerivAt.add B.hasFDerivAt).fderiv]
    rfl

private theorem first_product {U : Set E} (op : IsOpen U) {f g h : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (d : Fin 4) : EqOn (dir (e d) (fun x => f x*g x*h x))
    (fun x => dir (e d) f x*g x*h x + f x*dir (e d) g x*h x + f x*g x*dir (e d) h x) U := by
  intro x hx
  have diff {f : E → ℝ} (reg : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
    (reg.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
  unfold dir
  rw [((((diff hf).hasFDerivAt.mul (diff hg).hasFDerivAt).mul (diff hh).hasFDerivAt)).fderiv]
  simp [ContinuousLinearMap.add_apply]
  <;> ring

theorem triple_actual {U : Set E} (op : IsOpen U) {f g h : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (x : E) (hx : x ∈ U) (s u v w : Lists) :
    triple s (fun l => W l f x) (fun l => W l g x) (fun l => W l h x) u v w =
    W s.reverse (fun y => W u f y * W v g y * W w h y) x := by
  induction s generalizing u v w with
  | nil => rfl
  | cons d s ih =>
    simp only [triple,List.reverse_cons,W_append]
    rw [ih,ih,ih]
    have F : ∀ l, ContDiffOn ℝ ∞ (W l f) U := fun l => word_smooth op hf _
    have G : ∀ l, ContDiffOn ℝ ∞ (W l g) U := fun l => word_smooth op hg _
    have H : ∀ l, ContDiffOn ℝ ∞ (W l h) U := fun l => word_smooth op hh _
    have r := W_congr op (first_product op (F u) (G v) (H w) d) s.reverse hx
    change _ = W s.reverse (dir (e d) (fun y => W u f y * W v g y * W w h y)) x
    rw [r]
    change _ = W s.reverse (fun y => W (d::u) f y * W v g y * W w h y + W u f y * W (d::v) g y * W w h y + W u f y * W v g y * W (d::w) h y) x
    rw [W_add op ((((F (d::u)).mul (G v)).mul (H w)).add (((F u).mul (G (d::v))).mul (H w)))
      (((F u).mul (G v)).mul (H (d::w))) s.reverse hx]
    dsimp only
    exact congrArg (fun t => t + W s.reverse (fun y => W u f y * W v g y * W (d::w) h y) x)
      (W_add op (((F (d::u)).mul (G v)).mul (H w)) (((F u).mul (G (d::v))).mul (H w)) s.reverse hx).symm

theorem triple_trunc {k l : ℕ} {U : Set E} (op : IsOpen U) {f g h : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    {x : E} (hx : x ∈ U) (s u v w : Lists)
    (hu : s.length + u.length ≤ k) (hv : s.length + v.length ≤ l) (hw : s.length+w.length ≤ l) :
    triple s (getJ (derivatives (k:=k) f x)) (getJ (derivatives (k:=l) g x))
      (getJ (derivatives (k:=l) h x)) u v w =
    triple s (fun a => W a f x) (fun a => W a g x) (fun a => W a h x) u v w := by
  induction s generalizing u v w with
  | nil => simp only [List.length_nil,zero_add] at *; simp [triple,get_derivatives op hf hx _ hu,
      get_derivatives op hg hx _ hv,get_derivatives op hh hx _ hw]
  | cons d s ih =>
    simp only [List.length_cons] at hu hv hw
    simp only [triple]
    rw [ih (d::u) v w (by simp; omega) (by omega) (by omega),
        ih u (d::v) w (by omega) (by simp; omega) (by omega),
        ih u v (d::w) (by omega) (by omega) (by simp; omega)]

def jetMap (z : Inputs) (q : OutIx) : ℝ :=
  ∑ t : Fin 8, triple (letters q.2).reverse (getJ (fun u => z (.inr u)))
    (getJ (fun u => z (.inl (t,u)))) (getJ (fun u => z (.inl (t,u))))
    [] [ixL q.1] [ixR q.1]

theorem jetMap_smooth : ContDiff ℝ 1 jetMap := by
  apply contDiff_pi.mpr
  intro q
  apply ContDiff.sum
  intro t _
  have get {k : ℕ} (I : J k → InIx) (l : Lists) :
      ContDiff ℝ 1 (fun z : Inputs => getJ (fun a => z (I a)) l) := by
    by_cases h : l.length ≤ k
    · simpa only [getJ,dif_pos h] using (contDiff_apply ℝ ℝ (I (index l h)) : ContDiff ℝ 1 fun z : Inputs => z (I (index l h)))
    · simp only [getJ,dif_neg h]; exact contDiff_const
  have reg (s u v w : Lists) : ContDiff ℝ 1 (fun z : Inputs =>
      triple s (getJ (fun a => z (.inr a))) (getJ (fun a => z (.inl (t,a))))
        (getJ (fun a => z (.inl (t,a)))) u v w) := by
    induction s generalizing u v w with
    | nil => exact ((get _ u).mul (get _ v)).mul (get _ w)
    | cons d s ih => exact ((ih (d::u) v w).add (ih u (d::v) w)).add (ih u v (d::w))
  exact reg _ _ _ _

def encode (b : E → ℝ) (F : E → Fin 8 → ℝ) (x : E) : Inputs :=
  Sum.elim (fun q => derivatives (fun y => F y q.1) x q.2) (derivatives b x)

theorem jetMap_correct {U : Set E} (op : IsOpen U) {F : E → Fin 8 → ℝ} {b : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hb : ContDiffOn ℝ ∞ b U) {x : E} (hx : x ∈ U) (q : OutIx) :
    jetMap (encode b F x) q = W (letters q.2) (fun y => ∑ t : Fin 8,
      b y * dir (e (ixL q.1)) (fun v => F v t) y * dir (e (ixR q.1)) (fun v => F v t) y) x := by
  have cf (t : Fin 8) : ContDiffOn ℝ ∞ (fun y => F y t) U := (contDiff_apply ℝ ℝ t).comp_contDiffOn hF
  have sm (t : Fin 8) := (hb.mul (dir_smooth op (cf t) (e (ixL q.1)))).mul
    (dir_smooth op (cf t) (e (ixR q.1)))
  rw [W_sum Finset.univ _ op (fun t _ => sm t) _ hx]
  apply Finset.sum_congr rfl
  intro t _
  have h12 := letters_length q.2
  change triple _ (getJ (derivatives (k:=32) b x)) (getJ (derivatives (k:=33) (fun y => F y t) x))
    (getJ (derivatives (k:=33) (fun y => F y t) x)) _ _ _ = _
  rw [triple_trunc op hb (cf t) (cf t) hx _ _ _ _ (by simpa) (by simp; omega) (by simp; omega),
    triple_actual op hb (cf t) (cf t) x hx,List.reverse_reverse]
  rfl

end
end Conformal49.Sharpness
