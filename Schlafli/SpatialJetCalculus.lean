import Schlafli.SmoothGalerkinLimitRhs
import Schlafli.PhysicalTimeMultipliers
import Schlafli.MixedSmoothEvolution

namespace Schlafli.SpatialJetCalculus
open Set Filter PhysicalGalerkin SmoothGalerkinLimit SmoothGalerkinLimitPDE DifferentiatedGalerkinData
open scoped Topology
noncomputable section
abbrev Word := List (Fin 2)
abbrev Family (a b : ℝ) := Word → Slab a b

/-- Each derivative of a product has one term for every allocation of its
ordered derivative slots to the two factors. Repeated slots keep multiplicity. -/
def splits : Word → List (Word × Word)
  | [] => [([],[])]
  | j::s => ((splits s).map fun p => (j::p.1,p.2)) ++ ((splits s).map fun p => (p.1,j::p.2))

def applyList {S R : Type*} [AddMonoid R] (s : List S) (f : S → R) : R :=
  (s.map f).sum

def product {a b : ℝ} (F G : Family a b) (s : Word) : Slab a b :=
  applyList (splits s) (fun p => F p.1 * G p.2)

def Next {a b : ℝ} (j : Fin 2) (F G : Slab a b) : Prop :=
  ∀ (t : Time a b) (x : Space) (r : ℝ),
    HasDerivAt (fun h => F (t,shift j h+x)) (G (t,shift j r+x)) r

def Tower {a b : ℝ} (F : Family a b) : Prop := ∀ j s, Next j (F s) (F (j::s))

private theorem sum_step {a b : ℝ} {S : Type*} (s : List S) {j : Fin 2} (f g : S → Slab a b)
    (h : ∀ i ∈ s, Next j (f i) (g i)) : Next j (applyList s f) (applyList s g) := by
  induction s with
  | nil => intro t x r; exact hasDerivAt_const r 0
  | cons i s ih =>
    intro t x r
    exact (h i (List.mem_cons_self) t x r).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) t x r)

private theorem sum_split {S R : Type*} [AddCommMonoid R] (s : List S) (f g : S → R) :
    applyList s (fun i => f i+g i) = applyList s f + applyList s g := by
  induction s with
  | nil => simp [applyList]
  | cons i s ih =>
    change (f i+g i)+applyList s _ = (f i+applyList s f)+(g i+applyList s g)
    rw [ih]; abel

theorem product_tower {a b : ℝ} (A B : Family a b) (aJ : Tower A) (bJ : Tower B) :
    Tower (product A B) := by
  intro j s
  let left := fun p : Word × Word => A (j::p.1) * B p.2
  let right := fun p : Word × Word => A p.1 * B (j::p.2)
  have d := sum_step (splits s) (j:=j) (fun p => A p.1*B p.2) (fun p => left p+right p)
    (fun p _ t x r => (aJ j p.1 t x r).mul (bJ j p.2 t x r))
  change Next j (product A B s) _
  have eq : product A B (j::s) = applyList (splits s) (fun p => left p+right p) := by
    rw [sum_split]
    simp only [product,applyList,splits,List.map_append,List.sum_append,List.map_map]
    rfl
  rw [eq]; exact d

theorem add_tower {a b : ℝ} (A B : Family a b) (aJ : Tower A) (bJ : Tower B) :
    Tower (A+B) := fun j s t x r => (aJ j s t x r).add (bJ j s t x r)

theorem sum_tower {a b : ℝ} {I : Type*} (s : Finset I) (A : I → Family a b)
    (h : ∀ i ∈ s, Tower (A i)) : Tower (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j w t x r; simpa using hasDerivAt_const (c:=(0:ℂ)) r
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_tower _ _ (h i (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

def shifted {a b : ℝ} (F : Family a b) (j : Fin 2) : Family a b := fun s => F (s++[j])

theorem shifted_tower {a b : ℝ} (U : Family a b) (hu : Tower U) (j : Fin 2) :
    Tower (shifted U j) := fun k s => hu k (s++[j])

/-- A spatial derivative of the actual RHS expressed using the product rule
and the same three components and first order matrices as the physical PDE. -/
def rhs {a b : ℝ} (A : Fin 2 → Comps → Comps → Family a b)
    (B : Comps → Comps → Family a b) (f U : Comps → Family a b) (i : Comps) : Family a b :=
  (∑ l, (product (B i l) (U l) + (product (A 0 i l) (shifted (U l) 0) +
    product (A 1 i l) (shifted (U l) 1)))) + f i

theorem rhs_tower {a b : ℝ} (A : Fin 2 → Comps → Comps → Family a b)
    (B : Comps → Comps → Family a b) (f U : Comps → Family a b)
    (aJ : ∀ j i l, Tower (A j i l)) (bJ : ∀ i l, Tower (B i l))
    (fJ : ∀ i, Tower (f i)) (uJ : ∀ i, Tower (U i)) (i : Comps) : Tower (rhs A B f U i) :=
  add_tower _ _ (sum_tower _ _ (fun l _ => add_tower _ _ (product_tower _ _ (bJ i l) (uJ l))
    (add_tower _ _ (product_tower _ _ (aJ 0 i l) (shifted_tower _ (uJ l) 0))
      (product_tower _ _ (aJ 1 i l) (shifted_tower _ (uJ l) 1))))) (fJ i)

theorem rhs_base {a b : ℝ} (A : Fin 2 → Comps → Comps → Family a b)
    (B : Comps → Comps → Family a b) (f U : Comps → Family a b) (i : Comps) :
    rhs A B f U i [] = SmoothGalerkinLimitSolution.Rhs (fun j i l => A j i l []) (fun i l => B i l [])
      (fun i => f i []) (fun i => U i []) (fun j i => U i [j]) i := by
  simp [rhs,product,applyList,splits,shifted,SmoothGalerkinLimitSolution.Rhs,Finset.sum_apply]

#print axioms rhs_tower
#print axioms rhs_base
end
end Schlafli.SpatialJetCalculus
