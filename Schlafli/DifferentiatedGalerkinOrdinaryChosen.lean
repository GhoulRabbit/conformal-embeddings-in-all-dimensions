import Schlafli.DifferentiatedGalerkinFiniteChosen
import Schlafli.DifferentiatedGalerkinInputFrechet

namespace Schlafli.DifferentiatedGalerkinOrdinaryChosen
open Set Filter PhysicalGalerkin GlobalPeriodicBounds DifferentiatedGalerkinData
open SpatialJetCalculus SpatialJetGradient DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinMixedEquation
open DifferentiatedGalerkinMixedWords DifferentiatedGalerkinGlobalData DifferentiatedGalerkinInputFrechet
open DifferentiatedGalerkinChosen DifferentiatedGalerkinSharpTrace DifferentiatedGalerkinSharpBounds
open DifferentiatedGalerkinLimit DifferentiatedGalerkinActualNorm DifferentiatedGalerkinSobolev
open SmoothGalerkinLimit SmoothGalerkinLimitPDE SmoothGalerkinLimitJets
open scoped Topology ContDiff
noncomputable section
set_option maxHeartbeats 1600000

/-- An ordinary Euclidean C^m derivative bound on the entire closed slab. -/
def upper (a b : ℝ) (D : Datum) (m : ℕ) (C : ℝ) :=
  ∀ x : ℝ×ℝ, ∀ t∈Icc a b, ‖iteratedFDeriv ℝ m (GlobalPeriodicInput.pull D.val) (t,x)‖≤C

def entry (A : Fin 2 → Comps → Comps → Datum) (B : Comps → Comps → Datum) : Entry → Datum
  | .first j i l => A j i l
  | .lower i l => B i l

private theorem high_witness {a b : ℝ} (ab : a≤b) (D : Datum) {T h : ℝ} (ht : 1≤T) (hh : 0≤h)
    (P : ℕ → ℝ) (hn : ∀ m,0≤P m) (m : ℕ)
    (zero : upper a b D 0 (P 0*T^0*h)) (high : upper a b D m (P m*T^m*h))
    (t : ℝ) (ti : t∈Icc a b) :
    PureBound m (slice ab (slab D a b) t) ((P 0+P m)*T^m*h) := by
  have tn := zero_le_one.trans ht
  apply pure_le ab D m t ti _ (by have := hn 0;have := hn m;positivity)
  · intro x; apply (zero x t ti).trans; rw [pow_zero,mul_one]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (hn m)).trans
      (le_mul_of_one_le_right (add_nonneg (hn 0) (hn m)) (one_le_pow₀ ht))) hh
  · intro x; exact (high x t ti).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hn 0)) (pow_nonneg tn _)) hh)

/-- Finite-order, reusable exact-solution bound entirely in terms of ordinary Cartesian
derivatives of the original periodic coefficient and forcing fields. No estimates on the
Fourier coefficients, chosen solution, or its mixed derivatives are assumptions. -/
theorem given_z {I : Type*} {a b : ℝ} (hab : a<b) (T h : I → ℝ) (ht : ∀ n,1≤T n) (hh : ∀ n,0≤h n)
    (A : I → Fin 2 → Comps → Comps → Datum) (B : I → Comps → Comps → Datum) (f : I → Comps → Datum)
    {c M G H : ℝ} (hc : 0<c) (hm : 0≤M) (z : I → Index → Trace a b)
    (cert : ∀ n, Certificate hab.le (fun j i l => slab (A n j i l) a b)
      (fun i l => slab (B n i l) a b) (fun i => slab (f n i) a b) c M G H (z n))
    (J : ℕ) (K L : ℝ) (kn : 0≤K) (ln : 0≤L) (X Y : ℕ → ℝ) (xn : ∀ m,0≤X m) (yn : ∀ m,0≤Y m)
    (fixed : ∀ n e m, m≤4 → upper a b (entry (A n) (B n) e) m K)
    (forcingLow : ∀ n i m, m≤3 → upper a b (f n i) m (L*h n))
    (coeff : ∀ n e m, m≤J+2 → upper a b (entry (A n) (B n) e) m (X m*(T n)^m))
    (source : ∀ n i m, m≤J+2 → upper a b (f n i) m (Y m*(T n)^m*h n)) :
    ∀ q i (s : Word), q+s.length≤J → Bound T (fun n => (T n)^2*h n) a b (q+s.length)
      (fun n x => jet hab.le x q (jets (fun k => z n (i,k)) s)) := by
  let AA := fun n j i l => slab (A n j i l) a b
  let BB := fun n i l => slab (B n i l) a b
  let ff := fun n i => slab (f n i) a b
  choose P F qual using fun n => GlobalPeriodicBounds.at_order a b hab.le (A n) (B n) (f n)
  let E := fun m => matrixSup m (X 0+X m)
  let W := fun m => forcingSup m (Y 0+Y m)
  have fixedP (n) (e : Entry) (k) (km : k≤4) (r) (hr : r∈Icc a b) :
      PureBound k (slice hab.le (slab (entry (A n) (B n) e) a b) r) K :=
    pure_le hab.le _ k r hr K kn (fun x => fixed n e 0 (by omega) x r hr) (fun x => fixed n e k km x r hr)
  have forceP (n i r) (hr : r∈Icc a b) : PureBound 3 (slice hab.le (ff n i) r) (L*h n) :=
    pure_le hab.le _ 3 r hr _ (mul_nonneg ln (hh n))
      (fun x => forcingLow n i 0 (by decide) x r hr) (fun x => forcingLow n i 3 (by decide) x r hr)
  have hig (n) (e : Entry) (m) (mj : m≤J+2) (r) (hr : r∈Icc a b) : PureBound m
      (slice hab.le (slab (entry (A n) (B n) e) a b) r) ((X 0+X m)*(T n)^m) := by
    have w := high_witness hab.le (entry (A n) (B n) e) (h:=1) (ht n) zero_le_one X xn m
      (by simpa only [mul_one] using coeff n e 0 (by omega)) (by simpa only [mul_one] using coeff n e m mj) r hr
    simpa only [mul_one] using w
  apply DifferentiatedGalerkinFiniteChosen.given_z hab T h ht hh AA BB ff
    (fun n j i l => GlobalPeriodicInput.regular a b hab.le _ (A n j i l).smooth [])
    (fun n i l => GlobalPeriodicInput.regular a b hab.le _ (B n i l).smooth [])
    (fun n i => GlobalPeriodicInput.regular a b hab.le _ (f n i).smooth [])
    hc hm (low:=coefficientBound 1 K) (E₃:=matrixSup 3 K) (L:=forcingSup 3 L) (sq_nonneg _)
    (by unfold forcingSup;positivity) z cert P F (fun n m _ r hr => qual n m r hr)
    J E W (fun m => by dsimp [E,matrixSup];positivity) (fun m => by dsimp [W,forcingSup];positivity) _ _ _ _ _
  · intro n r hr
    have lo := coefficient_moment 1 (first hab.le (AA n) r) (lower hab.le (BB n) r)
      (fun j i l => fixedP n (.first j i l) 4 (by decide) r hr) (fun i l => fixedP n (.lower i l) 4 (by decide) r hr)
    have nn : 0≤DifferentiatedGalerkinClosed.moment 1 (first hab.le (AA n) r) (lower hab.le (BB n) r) := by
      unfold DifferentiatedGalerkinClosed.moment; apply tsum_nonneg; intro k
      unfold DifferentiatedGalerkinTame.weighted DifferentiatedGalerkinTame.envelope DifferentiatedGalerkinTame.scalarSize DifferentiatedGalerkinTame.rho
      positivity
    exact ⟨lo.1,pow_le_pow_left₀ nn lo.2 2⟩
  · intro n r hr
    have d : AtOrder 3 (first hab.le (AA n) r) (lower hab.le (BB n) r) (src hab.le (ff n) r) K (L*h n) :=
      ⟨fun j i l => fixedP n (.first j i l) 3 (by decide) r hr,fun i l => fixedP n (.lower i l) 3 (by decide) r hr,fun i => forceP n i r hr⟩
    have sp := uniform_spectrum d
    exact ⟨sp.coeffSum,sp.sourceSum,sp.coeffBound,sp.sourceBound.trans_eq (by unfold forcingSup;ring)⟩
  · intro n m _ mj r hr
    have d : AtOrder m (first hab.le (AA n) r) (lower hab.le (BB n) r) (src hab.le (ff n) r)
        ((X 0+X m)*(T n)^m) ((Y 0+Y m)*(T n)^m*h n) :=
      ⟨fun j i l => hig n (.first j i l) m mj r hr,fun i l => hig n (.lower i l) m mj r hr,
        fun i => high_witness hab.le _ (ht n) (hh n) Y yn m (source n i 0 (by omega)) (source n i m mj) r hr⟩
    have sp := uniform_spectrum d
    exact ⟨sp.coeffSum,sp.sourceSum,sp.coeffBound.trans_eq (by dsimp [E,matrixSup];ring),
      sp.sourceBound.trans_eq (by dsimp [W,forcingSup];ring)⟩
  · intro q e s ord
    refine ⟨X (q+s.length),xn _,fun n x t ti => ?_⟩
    have d := (native_le (entry (A n) (B n) e) q s x t).trans (coeff n e _ (by omega) x t ⟨ti.1.le,ti.2.le⟩)
    cases e <;> simpa only [AA,BB,ent,entry,native_eq hab.le _ q s x t ti,mul_one] using d
  · intro q i s ord
    refine ⟨Y (q+s.length),yn _,fun n x t ti => ?_⟩
    have d := (native_le (f n i) q s x t).trans (source n i _ (by omega) x t ⟨ti.1.le,ti.2.le⟩)
    simpa only [ff,native_eq hab.le _ q s x t ti] using d

#print axioms given_z
end
end Schlafli.DifferentiatedGalerkinOrdinaryChosen
