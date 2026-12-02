import Schlafli.DifferentiatedGalerkinGlobalData
import Schlafli.CoordinateFrechetWords
import Schlafli.DirectionalSlabJets

namespace Schlafli.DifferentiatedGalerkinInputFrechet
open Set PhysicalGalerkin GlobalPeriodicBounds SpatialJetCalculus SpatialJetGradient DifferentiatedGalerkinData
open DifferentiatedGalerkinMixedGrowth DifferentiatedGalerkinMixedEquation DifferentiatedGalerkinGlobalData
open SmoothGalerkinLimitPDE
open scoped Topology ContDiff
noncomputable section

private theorem words_congr {Ω : Set SpatialJetSmooth.P} (op : IsOpen Ω) {f g : SpatialJetSmooth.P → ℂ}
    (eq : EqOn f g Ω) (s : List SpatialJetSmooth.P) :
    EqOn (DirectionalJetWords.word s f) (DirectionalJetWords.word s g) Ω := by
  induction s with
  | nil => exact eq
  | cons j s ih => exact DirectionalJetWords.dir_congr op ih j

/-- Each actual torus time-space jet at every point of the global cover is bounded
by the ordinary Euclidean derivative of exactly the same order, even at either
endpoint of any later choice of compact evolution strip. -/
theorem native_le (D : Datum) (q : ℕ) (s : Word) (x : ℝ×ℝ) (t : ℝ) :
    ‖native D q s x t‖≤‖iteratedFDeriv ℝ (q+s.length) (GlobalPeriodicInput.pull D.val) (t,x)‖ := by
  let a := t-1
  let b := t+1
  have ab : a≤b := by dsimp [a,b]; linarith
  have ti : t∈Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  let U := GlobalPeriodicInput.family a b D.val D.smooth
  let L := List.replicate q (DirectionalJetWords.axis 0) ++ s.map (DirectionalJetWords.axis ∘ Fin.succ)
  have hlen : L.length=q+s.length := by simp [L]
  have op : IsOpen (SpatialJetSmooth.region a b) := isOpen_Ioo.prod isOpen_univ
  have p : (t,x)∈SpatialJetSmooth.region a b := ⟨ti,mem_univ _⟩
  have cs : SpatialJetSmooth.smooth ab ∞ U := GlobalPeriodicInput.regular a b ab _ D.smooth
  have eq : EqOn (GlobalPeriodicInput.pull D.val) (SpatialJetSmooth.lift ab (U [])) (SpatialJetSmooth.region a b) := by
    intro y hy
    change D.val (y.1,dx y.2)=D.val ((projIcc a b ab y.1).val,dx y.2)
    rw [projIcc_of_mem ab ⟨hy.1.1.le,hy.1.2.le⟩]
  have hword : DirectionalJetWords.word L (SpatialJetSmooth.lift ab (U [])) (t,x)=jet ab x q (U s) t := by
    unfold L; rw [DirectionalJetWords.word_append]
    exact DirectionalSlabJets.mixed ab U (GlobalPeriodicInput.tower a b _ D.smooth) cs q s x t ti
  have out := (words_congr op eq L p).trans hword
  have nj := native_eq ab D q s x t ti
  rw [native_words ab D s] at nj
  rw [← nj,← out]
  have entries := CoordinateFrechetWords.entries isOpen_univ D.smooth.contDiffOn L.length L.get (t,x) (mem_univ _)
  rw [List.ofFn_get] at entries
  rw [entries,←hlen]
  have uni (j : Fin 3) : ‖DirectionalJetWords.axis j‖=1 := by fin_cases j <;> norm_num [DirectionalJetWords.axis,Prod.norm_def]
  have units (v : SpatialJetSmooth.P) (hv : v∈L) : ‖v‖=1 := by
    rcases List.mem_append.mp hv with h|h
    · exact (List.eq_of_mem_replicate h) ▸ uni 0
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact uni j.succ
  have norm := (iteratedFDeriv ℝ L.length (GlobalPeriodicInput.pull D.val) (t,x)).le_opNorm L.get
  simpa only [fun i => units (L.get i) (List.get_mem _ _),Finset.prod_const_one,mul_one] using norm

/-- Two ordinary derivative orders on the globally smooth periodic input are enough:
its value and its highest pure derivative. -/
theorem pure_le {a b : ℝ} (ab : a≤b) (D : Datum) (m : ℕ) (t : ℝ) (ht : t∈Icc a b)
    (C : ℝ) (c : 0≤C) (base : ∀ x, ‖iteratedFDeriv ℝ 0 (GlobalPeriodicInput.pull D.val) (t,x)‖≤C)
    (high : ∀ x, ‖iteratedFDeriv ℝ m (GlobalPeriodicInput.pull D.val) (t,x)‖≤C) :
    PureBound m (slice ab (slab D a b) t) C := by
  apply pure ab D m t ht C c
  · intro x; simpa only [native,iteratedDeriv_zero,Nat.zero_add,List.length_nil] using (native_le D 0 [] x t).trans (base x)
  · intro j x
    have h := native_le D 0 (List.replicate m j) x t
    rw [List.length_replicate,Nat.zero_add] at h
    simpa only [native,iteratedDeriv_zero] using h.trans (high x)

#print axioms pure_le
#print axioms native_le
end
end Schlafli.DifferentiatedGalerkinInputFrechet
