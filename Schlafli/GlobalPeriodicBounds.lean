import Schlafli.GlobalPeriodicTime
import Schlafli.DifferentiatedGalerkinSharpTrace
import Schlafli.DifferentiatedGalerkinLimit

namespace Schlafli.GlobalPeriodicBounds
open Set PhysicalGalerkin DifferentiatedGalerkinData DifferentiatedGalerkinLimit
open SmoothGalerkinLimit SmoothGalerkinLimitPDE DifferentiatedGalerkinSharpTrace GlobalPeriodicInput
open scoped ContDiff
noncomputable section

private theorem weaken {p : ℕ} {F : Field} {B C : ℝ} (h : PureBound p F B) (le : B≤C) : PureBound p F C := by
  refine ⟨h.zeroth.trans le,fun j => ?_⟩
  obtain ⟨v,h0,hp,d⟩ := h.pure j; exact ⟨v,h0,hp.trans le,d⟩

structure Datum where
  val : R → ℂ
  smooth : ContDiff ℝ ∞ (pull val)

def slab (u : Datum) (a b : ℝ) := family a b u.val u.smooth []

private theorem finite_bounds {I : Type*} [Fintype I] (U : I → Datum) (a b : ℝ) (ab : a≤b) (p : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ i t, t∈Icc a b → PureBound p (slice ab (slab (U i) a b) t) C := by
  classical
  choose C nn bd using fun i => raw_bounds a b ab (U i).val (U i).smooth p
  exact ⟨∑ i,C i,Finset.sum_nonneg (fun i _ => nn i),fun i t ht => weaken (bd i t ht)
    (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ i))⟩

/-- Every order in the physical finite system is uniformly bounded on the closed
strip for globally smooth periodic principal/lower coefficients and forcing. -/
theorem at_order (a b : ℝ) (ab : a≤b) (A : Fin 2 → Comps → Comps → Datum)
    (B : Comps → Comps → Datum) (f : Comps → Datum) :
    ∃ P F : ℕ → ℝ, ∀ m, ∀ r∈Icc a b,
      AtOrder m (first ab (fun j i l => slab (A j i l) a b) r)
        (lower ab (fun i l => slab (B i l) a b) r) (src ab (fun i => slab (f i) a b) r) (P m) (F m) := by
  choose X nx bx using finite_bounds (I:=Fin 2 × Comps × Comps) (fun v => A v.1 v.2.1 v.2.2) a b ab
  choose Y ny byy using finite_bounds (I:=Comps × Comps) (fun v => B v.1 v.2) a b ab
  choose Z nz bz using finite_bounds f a b ab
  refine ⟨fun m => X m+Y m,Z,fun m r hr => ?_⟩
  exact ⟨fun j i l => weaken (bx m (j,i,l) r hr) (le_add_of_nonneg_right (ny m)),
    fun i l => weaken (byy m (i,l) r hr) (le_add_of_nonneg_left (nx m)),fun i => bz m i r hr⟩
#print axioms at_order
end
end Schlafli.GlobalPeriodicBounds