import Conformal49.GeometricCofactor
import Conformal49.PhaseAdvection

/-! Exact evolution identity for the differential cofactor of the geometric system. -/
namespace Conformal49.ScalarizedEvolution
open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open HamiltonFamily HamiltonJacobi OscillatoryWords OscillatoryExpansion GeometricCofactor
open scoped Topology ContDiff
noncomputable section

private def gather (f : Fin 4 → Fin 4 → Perm3 → ℂ) : ℂ :=
  ∑ ν, ∑ j, ∑ σ, (weight j ν σ : ℂ) * f ν j σ

private def gatherReal (f : Fin 4 → Fin 4 → Perm3 → ℝ) : ℝ :=
  ∑ ν, ∑ j, ∑ σ, weight j ν σ * f ν j σ

private theorem gather_sum (s : Finset ℕ) (f : ℕ → Fin 4 → Fin 4 → Perm3 → ℂ) :
    gather (fun ν j σ => ∑ n ∈ s, f n ν j σ) = ∑ n ∈ s, gather (f n) := by
  induction s using Finset.induction_on with
  | empty => simp [gather]
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    rw [← ih]
    simp [gather,mul_add,Finset.sum_add_distrib]

private theorem gather_factor (a b : ℂ) (f : Fin 4 → Fin 4 → Perm3 → ℝ) :
    gather (fun ν j σ => a * (b * (f ν j σ : ℂ))) = a * (b * (gatherReal f : ℂ)) := by
  simp only [gather,gatherReal,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  ring

def operator (G : E → W) (u : Fin 4 → TimePhase → ℂ) (z : TimePhase) (i : Fin 4) :=
  gather fun ν j σ => OscillatoryExpansion.word (term G i j ν σ) (u ν) z

def coefficient (G : E → W) (S : TimePhase → ℝ) (u : Fin 4 → TimePhase → ℝ)
    (n : ℕ) (i : Fin 4) (z : TimePhase) :=
  gatherReal fun ν j σ => coeff (term G i j ν σ) S (u ν) n z

theorem smooth_coefficient {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    {u : Fin 4 → TimePhase → ℝ} (hu : ∀ j, ContDiffOn ℝ ord (u j) U) (n : ℕ) (i : Fin 4) :
    ContDiffOn ℝ ord (coefficient G S u n i) U := by
  unfold coefficient gatherReal
  apply ContDiffOn.sum
  intro ν _
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro σ _
  exact contDiffOn_const.mul (smooth_coeff uo _ (term_smooth op hg piv inside i j ν σ) hs (hu ν) n)

theorem fourth (G : E → W) (S : TimePhase → ℝ) (u : Fin 4 → TimePhase → ℝ) (z : TimePhase) (i : Fin 4) :
    coefficient G S u 4 i z = PhaseRays.energy G (z.2.1,covector S z) * u i z := by
  have row (ν : Fin 4) : ∑ j, ∑ σ, weight j ν σ * coeff (term G i j ν σ) S (u ν) 4 z =
      (if i=ν then PhaseRays.energy G (z.2.1,covector S z) else 0) * u ν z := by
    rw [← scalar_symbol G i ν z (covector S z)]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro σ _
    have leadingTerm := congrFun (leading (term G i j ν σ) S (u ν)) z
    change coeff (term G i j ν σ) S (u ν) 4 z = _ at leadingTerm
    rw [leadingTerm]; simp only [OscillatoryWords.principal]; ring
  unfold coefficient gatherReal
  simp_rw [row]
  simp [ite_mul]

theorem third {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    (u : Fin 4 → TimePhase → ℝ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U) {z : TimePhase}
    (hz : z ∈ U) (i : Fin 4) : coefficient G S u 3 i z = (∑ ν, damping G S z i ν * u ν z) +
      fderiv ℝ (u i) z (spatial (gradient (principalCoefficient G z.2.1,covector S z))) := by
  rw [← scalar_transport op hg piv uo inside hs u hu hz i]
  unfold coefficient gatherReal
  apply Finset.sum_congr rfl
  intro ν _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro σ _
  exact congrArg (weight j ν σ * ·)
    (congrFun (subleading (OperatorEntries.entry G i j) (minor G j ν σ) S (u ν)) z)

theorem expansion {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    (inside : ∀ z ∈ U, z.2.1 ∈ Ω) {S : TimePhase → ℝ} (hs : ContDiffOn ℝ ord S U)
    (u : Fin 4 → TimePhase → ℝ) (hu : ∀ j, ContDiffOn ℝ ord (u j) U) {z : TimePhase}
    (hz : z ∈ U) (i : Fin 4) (l : ℂ) :
    operator G (fun ν => packet l S (u ν)) z i =
      ∑ n ∈ Finset.range 5, l^n * packet l S (coefficient G S u n i) z := by
  let F (n : ℕ) (ν j : Fin 4) (σ : Perm3) := l^n * packet l S (coeff (term G i j ν σ) S (u ν) n) z
  have eqn : operator G (fun ν => packet l S (u ν)) z i =
      gather (fun ν j σ => ∑ n ∈ Finset.range 5, F n ν j σ) := by
    apply congrArg gather
    funext ν j σ
    exact exact_expansion uo _ (term_smooth op hg piv inside i j ν σ) hs (hu ν) l hz
  rw [eqn,gather_sum]
  apply Finset.sum_congr rfl
  intro n _
  exact gather_factor (l^n) (Complex.exp (l * (S z : ℂ))) _

def transportSystem (G : E → W) (S : TimePhase → ℝ) (u : Fin 4 → TimePhase → ℝ)
    (i : Fin 4) (z : TimePhase) : ℝ :=
  fderiv ℝ (u i) z (PhaseAdvection.drift G S z) + ∑ ν, damping G S z i ν * u ν z

private theorem dt_packet (l : ℂ) {S u : TimePhase → ℝ} {z : TimePhase}
    (ds : DifferentiableAt ℝ S z) (du : DifferentiableAt ℝ u z) :
    fderiv ℝ (packet l S u) z (1,0) = Complex.exp (l * (S z : ℂ)) *
      ((fderiv ℝ u z (1,0) : ℝ) + l * (fderiv ℝ S z (1,0) : ℝ) * (u z : ℂ)) := by
  have s := (Complex.ofRealCLM.hasFDerivAt.comp z ds.hasFDerivAt).const_mul l
  have a := Complex.ofRealCLM.hasFDerivAt.comp z du.hasFDerivAt
  have d := (s.cexp.mul a).fderiv
  change fderiv ℝ (packet l S u) z = _ at d
  rw [d]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,Function.comp_apply]
  ring

/-- The quartic term cancels identically. The cubic term is one transport
system with scalar drift; the three displayed lower coefficients are exact. -/
theorem evolution {Ω : Set E} (op : IsOpen Ω) {G : E → W} (hg : ContDiffOn ℝ ord G Ω)
    (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0) {U : Set TimePhase} (uo : IsOpen U)
    {S Y K} (law : Generates Ω G U S Y K) (u : Fin 4 → TimePhase → ℝ)
    (hu : ∀ j, ContDiffOn ℝ ord (u j) U) {z : TimePhase} (hz : z ∈ U) (i : Fin 4) (l : ℂ) :
    operator G (fun ν => packet l S (u ν)) z i + l^3 * fderiv ℝ (packet l S (u i)) z (1,0) =
      (∑ n ∈ Finset.range 3, l^n * packet l S (coefficient G S u n i) z) +
        l^3 * packet l S (transportSystem G S u i) z := by
  have inside := fun q (hq : q ∈ U) => (law.2.2.2.2 q hq).1
  have time := (law.2.2.2.2 z hz).2.2 (1,0)
  change fderiv ℝ S z (1,0) = K z ⬝ᵥ 0 + Y z ⬝ᵥ 0 - 1 * PhaseRays.energy G _ at time
  simp only [dotProduct_zero,add_zero,one_mul,zero_sub] at time
  let g := gradient (principalCoefficient G z.2.1,covector S z)
  have split : PhaseAdvection.drift G S z = (1,0) + spatial g := by ext <;> simp [PhaseAdvection.drift,g,spatial]
  let f (n : ℕ) := l^n * packet l S (coefficient G S u n i) z
  have five : ∑ n ∈ Finset.range 5, f n = ((∑ n ∈ Finset.range 3, f n) + f 3) + f 4 := by
    rw [Finset.sum_range_succ f 4,Finset.sum_range_succ f 3]
  rw [expansion op hg piv uo inside law.1 u hu hz]
  change (∑ n ∈ Finset.range 5, f n) + _ = _
  rw [five]
  dsimp only [f]
  rw [dt_packet l
      ((law.1.contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord]))
      (((hu i).contDiffAt (uo.mem_nhds hz)).differentiableAt (by simp [ord]))]
  simp only [packet,fourth,third op hg piv uo inside law.1 u hu hz,transportSystem,split,map_add,
    time,PhaseAdvection.momentum_eq law hz,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add]
  dsimp only [g]
  rw [PhaseAdvection.momentum_eq law hz]
  ring

end
end Conformal49.ScalarizedEvolution
