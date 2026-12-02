import Conformal49.LongCurve
import Conformal49.LongCauchyData

/-! The first extension in Long's induction starts with a curve constructed
from the metric, not with an assumed slice immersion. The two algebraic
rows below are its actual velocity and acceleration. -/
namespace Conformal49.LongSurfaceData
noncomputable section
open LongGram LongCurve LongCauchyData
open scoped Topology

variable {m : ℕ}
def coord (i : Fin (m+1)) : V m →L[ℝ] ℝ :=
  Fin.lastCases (ContinuousLinearMap.fst ℝ ℝ (Fin m → ℝ))
    (fun j => (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin m => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))) i

def frame (F : ℝ → V m) (t : ℝ) : Frame (m+1) 2 :=
  fun i => ![coord i (deriv F t), coord i (deriv (deriv F) t)]

private theorem contractions {F : ℝ → V m} {B : Vec m}
    (dF : HasDerivAt F (1,0) 0) (d2F : HasDerivAt (deriv F) (0,B) 0)
    (K : Vec m) (j : Fin 2) :
    contract (frame F 0) (fun i => (coord i (0,K)) • ContinuousLinearMap.id ℝ ℝ) j =
      (![0, ∑ i, B i * K i] j) • ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro s
  fin_cases j <;>
    simp [contract,frame,Fin.sum_univ_castSucc,coord,dF.deriv,d2F.deriv,
      ContinuousLinearMap.sum_apply,Finset.sum_mul,mul_assoc]

private theorem independent {F : ℝ → V m} {B : Vec m} (hne : B ≠ 0)
    (dF : HasDerivAt F (1,0) 0) (d2F : HasDerivAt (deriv F) (0,B) 0) :
    Function.Injective (frame F 0).mulVec := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  change B j ≠ 0 at hj
  intro v w h
  have tangent := congrFun h (Fin.last m)
  have normal := congrFun h j.castSucc
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,frame,coord,dF.deriv,d2F.deriv] at tangent normal
  have eq := normal.resolve_right hj
  funext k
  fin_cases k <;> assumption

/-- All geometric Cauchy equations on a single open interval-neighborhood
and both jets required to start the surface evolution. -/
def InitialLine (a c h G : ℝ → ℝ) (B K : Vec m) : Prop :=
    ∃ (U : Set ℝ) (F : ℝ → V m) (v : ℝ → Vec (m+1)) (r : ℝ → ℝ),
      IsOpen U ∧ 0 ∈ U ∧ AnalyticOnNhd ℝ F U ∧ AnalyticOnNhd ℝ v U ∧ AnalyticOnNhd ℝ r U ∧
      F 0 = 0 ∧ HasDerivAt F (1,0) 0 ∧ HasDerivAt (deriv F) (0,B) 0 ∧
      v 0 = 0 ∧ r 0 = 1 ∧ (∀ i, HasDerivAt (fun t => v t i) (coord i (0,K)) 0) ∧
      HasDerivAt r 0 0 ∧ ∀ t ∈ U, speedSq (deriv F t) = a t ∧
        (∑ i, coord i (deriv F t) * v t i) = c t ∧
        (∑ i, coord i (deriv (deriv F) t) * v t i) = G t ∧
        0 < r t ∧ (∑ i, (v t i)^2) + (r t)^2 = h t

/-- Starting with normalized metric traces a=g11, c=g12, h=g22 and
the normalized first-kind symbol G=Γ11,2, construct position and velocity
on the whole initial line near zero. The first two normal jets are B and K.
No CK or previously constructed isometry is an assumption. -/
theorem initial_line (a c h G : ℝ → ℝ) (B K : Vec m) (hne : B ≠ 0)
    (aa : AnalyticAt ℝ a 0) (ca : AnalyticAt ℝ c 0) (ha : AnalyticAt ℝ h 0)
    (Ga : AnalyticAt ℝ G 0) (a0 : a 0 = 1) (c0 : c 0 = 0) (h0 : h 0 = 1) (G0 : G 0 = 0)
    (da : HasDerivAt a 0 0) (dc : HasDerivAt c 0 0) (dh : HasDerivAt h 0 0)
    (dG : HasDerivAt G (∑ i, B i * K i) 0) : InitialLine a c h G B K := by
  obtain ⟨F,fa,F0,dF,d2F,metric⟩ := prescribed_curve a B aa a0 da
  let A := frame F
  let b : ℝ → Vec 2 := fun t => ![c t,G t]
  let W := fun i : Fin (m+1) => coord i (0,K) • ContinuousLinearMap.id ℝ ℝ
  have fa1 := fa.deriv
  have fa2 := fa1.deriv
  have Aanalytic (i : Fin (m+1)) (j : Fin 2) : AnalyticAt ℝ (fun y => A y i j) 0 := by
    fin_cases j
    · exact ((coord i).analyticAt _).comp fa1
    · exact ((coord i).analyticAt _).comp fa2
  have ba : AnalyticAt ℝ b 0 := by
    apply analyticAt_pi_iff.mpr
    intro j
    fin_cases j
    · exact ca
    · exact Ga
  have b0 : b 0 = 0 := by
    funext j; fin_cases j <;> simp [b,c0,G0]
  have zeroMap : (1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ) = 0 := by
    apply ContinuousLinearMap.ext
    intro s
    simp
  have db (j : Fin 2) : HasFDerivAt (fun t => b t j) (contract (A 0) W j) 0 := by
    rw [contractions dF d2F K j]
    fin_cases j
    · simpa [b,zeroMap] using dc.hasFDerivAt
    · convert dG.hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro s
      simp [mul_comm]
  have dh' : HasFDerivAt h (0 : ℝ →L[ℝ] ℝ) 0 := by simpa [zeroMap] using dh.hasFDerivAt
  obtain ⟨U,v,r,op,U0,va,ra,v0,r0,dv,dr,he⟩ :=
    velocity A b h W Aanalytic (independent hne dF d2F) ba b0 db ha h0 dh'
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ U ∧ AnalyticAt ℝ F t ∧ speedSq (deriv F t) = a t := by
    filter_upwards [op.mem_nhds U0,fa.eventually_analyticAt,metric] with t H₁ H₂ H₃ using ⟨H₁,H₂,H₃⟩
  obtain ⟨I,hI,oi,I0⟩ := mem_nhds_iff.mp ev
  refine ⟨I,F,v,r,oi,I0,fun t ht => (hI ht).2.1, fun t ht => va t (hI ht).1,
    fun t ht => ra t (hI ht).1,F0,dF,d2F,v0,r0,?_,?_,?_⟩
  · intro i
    simpa [W] using (dv i).hasDerivAt
  · simpa using dr.hasDerivAt
  · intro t ht
    obtain ⟨eqn,pos,sq⟩ := he t (hI ht).1
    exact ⟨(hI ht).2.2,congrFun eqn 0,congrFun eqn 1,pos,sq⟩

end
end Conformal49.LongSurfaceData
