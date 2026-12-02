import Schlafli.ThreeParameterMap
import Schlafli.ShrinkingGerm

namespace Schlafli.MetricSeedStartup
open ThreePolynomialSeed ThreeParameterMap ThreeReferenceData
open Filter Set
open scoped Topology
noncomputable section
abbrev InfOrder := ((↑(⊤ : ℕ∞)) : WithTop ℕ∞)
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
def dir (i : Fin 3) : Vec := (1:M3) i
def seedEntry (s : ℝ) (p q : Vec) (x : Vec) :=
  reducedMap s cubic seedNormal (quad schouten) x p q
def topGram (p q x : Vec) := dot (dcubic x p) (dcubic x q)
def linearTerm (p q x : Vec) := topGram p q x - (quad schouten x)^2*dot p q
def quadraticTerm (p q x : Vec) := quad schouten x * topGram p q x

theorem seed_polynomial (s : ℝ) (p q : Vec) :
    seedEntry s p q = s • linearTerm p q + s^2 • quadraticTerm p q := by
  funext x
  have hz := actual_seed_zero x p q
  simp only [seedEntry,reducedMap,(seed_fderiv x p).1,(seed_fderiv x p).2,
    (seed_fderiv x q).1,(seed_fderiv x q).2,ParameterBlowup.reduced,zero_mul,one_mul,
    zero_add,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,linearTerm,quadraticTerm,topGram] at hz ⊢
  linear_combination (1+s*quad schouten x)*hz

private theorem parts (p q : Vec) (n : WithTop ℕ∞) :
    ContDiff ℝ n (linearTerm p q) ∧ ContDiff ℝ n (quadraticTerm p q) := by
  have ev (i : Fin 3) : ContDiff ℝ n (fun x : Vec => x i) := contDiff_apply ℝ ℝ i
  have dc (w : Vec) : ContDiff ℝ n (fun x => dcubic x w) := by
    have e : (fun x => dcubic x w) = (fun x => fderiv ℝ cubic x w) := funext fun x => (seed_fderiv x w).1.symm
    rw [e]
    exact ((cubic_smooth (n:=n+1)).fderiv_right (m:=n) le_rfl).clm_apply contDiff_const
  have comp (w : Vec) (i : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) i : Vec →L[ℝ] ℝ).contDiff.comp (dc w)
  have gram : ContDiff ℝ n (topGram p q) :=
    (((comp p 0).mul (comp q 0)).add ((comp p 1).mul (comp q 1))).add ((comp p 2).mul (comp q 2))
  have sc : ContDiff ℝ n (quad schouten) := by
    unfold quad dot act
    repeat' first | exact contDiff_const | exact ev _ | apply ContDiff.mul | apply ContDiff.add
  exact ⟨gram.sub ((sc.pow 2).mul contDiff_const),sc.mul gram⟩

private theorem coefficient_small {K : Set Vec} (hk : IsCompact K)
    (p q : Vec) (j : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (seedEntry s p q) x‖ < δ := by
  have aa := (parts p q (j:WithTop ℕ∞)).1
  have bb := (parts p q (j:WithTop ℕ∞)).2
  let a := iteratedFDeriv ℝ j (linearTerm p q)
  let b := iteratedFDeriv ℝ j (quadraticTerm p q)
  have ac : Continuous a := aa.continuous_iteratedFDeriv le_rfl
  have bc : Continuous b := bb.continuous_iteratedFDeriv le_rfl
  apply hk.eventually_forall_of_forall_eventually
  intro y _
  have cc : Continuous (fun z : ℝ × Vec => ‖z.1 • a z.2 + z.1^2 • b z.2‖) :=
    ((continuous_fst.smul (ac.comp continuous_snd)).add
      ((continuous_fst.pow 2).smul (bc.comp continuous_snd))).norm
  have small := (cc.continuousAt (x:=(0,y))).eventually_lt (continuousAt_const (y:=δ))
    (show ‖(0:ℝ) • a y + (0:ℝ)^2 • b y‖ < δ by simpa using hd)
  filter_upwards [small] with z hz
  rcases z with ⟨s,x⟩
  rw [seed_polynomial]
  change ‖iteratedFDeriv ℝ j (s • linearTerm p q + s^2 • quadraticTerm p q) x‖ < δ
  rw [iteratedFDeriv_add_apply (f:=s • linearTerm p q) (g:=s^2 • quadraticTerm p q) (aa.contDiffAt.const_smul s) (bb.contDiffAt.const_smul (s^2)),
    iteratedFDeriv_const_smul_apply aa.contDiffAt,iteratedFDeriv_const_smul_apply bb.contDiffAt]
  exact hz

/-- For any compact K, one positive parameter s first controls the actual
reference P_s in every entry through order N; for that same fixed s, one
positive radius r then controls the normalized metric to the same order.
Both choices can be required below any prescribed positive upper bound. -/
theorem scales {Ω K : Set Vec} (o : IsOpen Ω) (origin : (0:Vec) ∈ Ω) (hK : IsCompact K)
    (g : Vec → M3) (hg : ∀ i j, ContDiffOn ℝ InfOrder (fun x => g x i j) Ω)
    (base : g 0=1) (N : ℕ) {ε S R : ℝ} (he : 0 < ε) (hS : 0 < S) (hR : 0 < R) :
    ∃ s ∈ Ioo 0 S, ∃ r ∈ Ioo 0 R, ∀ x ∈ K, r • x ∈ Ω ∧
      ∀ i j : Fin 3, ∀ k ≤ N,
        ‖iteratedFDeriv ℝ k (seedEntry s (dir i) (dir j)) x‖ < ε ∧
        ‖iteratedFDeriv ℝ k (fun y : Vec => (g (r • y) i j-(1:M3) i j)/s) x‖ < ε := by
  have sel : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j : Fin 3, ∀ k : Fin (N+1), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (k:ℕ) (seedEntry s (dir i) (dir j)) x‖ < ε := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    apply Filter.eventually_all.mpr; intro k
    exact coefficient_small hK _ _ _ he
  have sel' := (sel.and ((isOpen_Iio (a:=S)).mem_nhds hS)).filter_mono (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  obtain ⟨s,⟨seed,below⟩,above⟩ := (sel'.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  let h (i j : Fin 3) (x : Vec) := (g x i j-(1:M3) i j)/s
  have hh (i j) : ContDiffOn ℝ InfOrder (h i j) Ω := ((hg i j).sub contDiffOn_const).div_const s
  have zero (i j) : h i j 0=0 := by simp [h,base]
  have er : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j : Fin 3, ∀ x ∈ K, r • x ∈ Ω ∧
      ∀ k ≤ N, ‖iteratedFDeriv ℝ k (fun y : Vec => h i j (r • y)) x‖ < ε := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    exact ShrinkingGerm.small_finite_jet o origin hK (zero i j) (hh i j) N he
  have er' := (er.and ((isOpen_Iio (a:=R)).mem_nhds hR)).filter_mono (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  obtain ⟨r,⟨metr,below'⟩,above'⟩ := (er'.and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨s,⟨above,below⟩,r,⟨above',below'⟩,fun x hx => ⟨(metr 0 0 x hx).1,?_⟩⟩
  intro i j k hk
  exact ⟨seed i j ⟨k, by omega⟩ x hx,(metr i j x hx).2 k hk⟩

#print axioms seed_polynomial
#print axioms scales
end
end Schlafli.MetricSeedStartup

