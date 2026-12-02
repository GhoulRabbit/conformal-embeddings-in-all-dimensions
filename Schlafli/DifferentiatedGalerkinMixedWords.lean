import Schlafli.SpatialJetSmooth

namespace Schlafli.DifferentiatedGalerkinMixedWords
open PhysicalGalerkin SpatialJetCalculus
noncomputable section

inductive Entry where
  | first (d : Fin 2) (i l : Comps)
  | lower (i l : Comps)
deriving DecidableEq

/-- Every monomial has exactly one solution or forcing factor. All other
factors are derivatives of the original, variable coefficients. -/
inductive Term where
  | zero
  | state (i : Comps) (s : Word)
  | force (q : ℕ) (i : Comps) (s : Word)
  | add (x y : Term)
  | coeff (q : ℕ) (v : Entry) (s : Word) (x : Term)

def weight : Term → ℕ
  | .zero => 0
  | .state _ s => s.length
  | .force q _ s => q+s.length
  | .add x y => max (weight x) (weight y)
  | .coeff q _ s x => q+s.length+weight x

def total {α} : List α → (α → Term) → Term
  | [], _ => .zero
  | i::l, F => .add (F i) (total l F)

def piece (i l : Comps) (k : Option (Fin 2)) (s : Word) : Term :=
  total (splits s) (fun p =>
    match k with
    | none => .coeff 0 (.lower i l) p.1 (.state l p.2)
    | some d => .coeff 0 (.first d i l) p.1 (.state l (p.2++[d])))

def equation (i : Comps) (s : Word) : Term :=
  .add (total [0,1,2] (fun l => .add (piece i l none s)
    (.add (piece i l (some 0) s) (piece i l (some 1) s)))) (.force 0 i s)

def diff : Term → Term
  | .zero => .zero
  | .state i s => equation i s
  | .force q i s => .force (q+1) i s
  | .add x y => .add (diff x) (diff y)
  | .coeff q v s x => .add (.coeff (q+1) v s x) (.coeff q v s (diff x))

def iterate (n : ℕ) (x : Term) := diff^[n] x

theorem length_split (s : Word) (p : Word×Word) (h : p∈splits s) :
    p.1.length+p.2.length=s.length := by
  induction s generalizing p with
  | nil => simp [splits] at h; subst p; rfl
  | cons j s ih =>
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩ <;> have := ih v hv <;> simp only [List.length_cons] <;> omega

theorem weight_total {α} (l : List α) (F : α → Term) (d : ℕ)
    (h : ∀ i∈l, weight (F i)≤d) : weight (total l F)≤d := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih => exact max_le (h _ List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem weight_piece (i l : Comps) (k : Option (Fin 2)) (s : Word) :
    weight (piece i l k s)≤s.length+1 := by
  apply weight_total; intro p hp; have hh := length_split s p hp
  cases k <;> simp only [weight,Nat.zero_add,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem weight_equation (i : Comps) (s : Word) : weight (equation i s)≤s.length+1 := by
  apply max_le _ (by simp [weight])
  apply weight_total; intro l _
  exact max_le (weight_piece _ _ _ _) (max_le (weight_piece _ _ _ _) (weight_piece _ _ _ _))

/-- Algebraic reason the growth exponent has slope one, for every time derivative. -/
theorem weight_diff (x : Term) : weight (diff x)≤weight x+1 := by
  induction x with
  | zero => decide
  | state i s => exact weight_equation i s
  | force q i s => simp [diff,weight]; omega
  | add x y hx hy => simp only [diff,weight]; omega
  | coeff q v s x hx => simp only [diff,weight]; omega

theorem weight_iterate (n : ℕ) (x : Term) : weight (iterate n x)≤weight x+n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    change weight (diff^[n+1] x) ≤ _
    rw [Function.iterate_succ_apply']
    have a := weight_diff (iterate n x)
    change weight (diff (iterate n x)) ≤ _; omega

/-- Pointwise evaluation across arbitrary stages. The global amplitude h multiplies
the solution and forcing once, regardless of how many coefficient derivatives occur. -/
def eval (A : ℕ → Entry → Word → ℂ) (f : ℕ → Comps → Word → ℂ) (U : Comps → Word → ℂ) : Term → ℂ
  | .zero => 0
  | .state i s => U i s
  | .force q i s => f q i s
  | .add x y => eval A f U x + eval A f U y
  | .coeff q v s x => A q v s * eval A f U x

theorem growth {I : Type*} (T h : I → ℝ) (ht : ∀ i,1≤T i) (hh : ∀ i, 0≤h i)
    (A : I → ℕ → Entry → Word → ℂ) (f : I → ℕ → Comps → Word → ℂ) (U : I → Comps → Word → ℂ)
    (coef : ∀ q v s, ∃ C : ℝ, 0≤C ∧ ∀ i, ‖A i q v s‖≤C*(T i)^(q+s.length))
    (source : ∀ q j s, ∃ C : ℝ, 0≤C ∧ ∀ i, ‖f i q j s‖≤C*(T i)^(q+s.length)*h i)
    (base : ∀ j s, ∃ C : ℝ, 0≤C ∧ ∀ i, ‖U i j s‖≤C*(T i)^s.length*h i)
    (x : Term) : ∃ C : ℝ, 0≤C ∧ ∀ i, ‖eval (A i) (f i) (U i) x‖≤C*(T i)^(weight x)*h i := by
  induction x with
  | zero => exact ⟨0,le_rfl,by simp [eval]⟩
  | state j s => exact base j s
  | force q j s => exact source q j s
  | add x y hx hy =>
    obtain ⟨C,c,hx⟩ := hx; obtain ⟨D,d,hy⟩ := hy
    refine ⟨C+D,add_nonneg c d,fun i => (norm_add_le _ _).trans ((add_le_add (hx i) (hy i)).trans ?_)⟩
    let p := max (weight x) (weight y)
    have a := pow_le_pow_right₀ (ht i) (le_max_left (weight x) (weight y))
    have b := pow_le_pow_right₀ (ht i) (le_max_right (weight x) (weight y))
    exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a c) (hh i))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b d) (hh i))).trans_eq (by dsimp [weight]; ring)
  | coeff q v s x hx =>
    obtain ⟨C,c,hc⟩ := coef q v s; obtain ⟨D,d,hd⟩ := hx
    refine ⟨C*D,mul_nonneg c d,fun i => ?_⟩
    have t : 0≤T i := zero_le_one.trans (ht i)
    simp only [eval,norm_mul,weight,pow_add]
    exact (mul_le_mul (hc i) (hd i) (norm_nonneg _) (mul_nonneg c (pow_nonneg t _))).trans_eq (by rw [pow_add];ring)

#print axioms weight_iterate
#print axioms growth
end
end Schlafli.DifferentiatedGalerkinMixedWords
