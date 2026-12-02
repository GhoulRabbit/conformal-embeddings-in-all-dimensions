import Conformal49.LongThreeCoordinates

/-! The local embedding on the Cartesian domain and with the coordinate
derivatives used by the nine-row initial system for the four-dimensional
problem. Normal coordinates precede the three unit tangent coordinates. -/
namespace Conformal49.LongThreeCartesian
noncomputable section
open Set Filter LongGram LongThreeMetric LongThreeCK LongThreeEvolution
open LongThreeNormalize (form mixed)
open LongThreeSurfaceData (tangent transverse normal3)
open LongThreeRealization (Realized)
open LongSurfaceCK (D dirA linear_dir)
open Schlafli.DirectionalJetWords (dir dir_congr swap)
open scoped ContDiff Topology

abbrev X := Vec 3
def e (i : Fin 3) : X := Pi.single i 1
private def pr (i : Fin 3) : X →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i
def toZ : X →L[ℝ] Z := ((pr 0).prod (pr 1)).prod (pr 2)

def axis3 (i : Fin 3) : Z := ![sp 0,sp 1,t] i
def targetAxis (m : ℕ) (i : Fin 3) := ![tangent m 0,tangent m 1,transverse m] i
def second {m : ℕ} (B K L P Q R : Vec m) (i j : Fin 3) : Vec m :=
  (![![B,K,P],![K,L,Q],![P,Q,R]] i) j

def entry (g : Ambient) (i j : Fin 3) (z : X) : ℝ :=
  (!![g.tangent 0 0 (toZ z),g.tangent 0 1 (toZ z),g.mixed 0 (toZ z);
      g.tangent 1 0 (toZ z),g.tangent 1 1 (toZ z),g.mixed 1 (toZ z);
      g.mixed 0 (toZ z),g.mixed 1 (toZ z),g.transverse (toZ z)] i) j

theorem toZ_basis (i : Fin 3) : toZ (e i) = axis3 i := by
  fin_cases i <;> ext <;> simp [toZ,e,pr,axis3,axis,sp,t,LongSurfaceCK.dx,LongSurfaceCK.dt,Pi.single_apply]

private theorem toZ_injective : Function.Injective toZ := by
  intro x y h
  have h₀ := congrArg (fun z : Z => z.1.1) h
  have h₁ := congrArg (fun z : Z => z.1.2) h
  have h₂ := congrArg (fun z : Z => z.2) h
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

def Slice {m : ℕ} (g : Fin 3 → Fin 3 → X → ℝ) (B : Fin 3 → Fin 3 → Vec m) (F : X → Vec (m+3)) (U : Set X) : Prop :=
  IsOpen U ∧ 0 ∈ U ∧ AnalyticOnNhd ℝ F U ∧ Topology.IsEmbedding (fun x : U => F x.val) ∧
    (∀ z ∈ U, ∀ i j, dir (e i) F z ⬝ᵥ dir (e j) F z = g i j z) ∧
    F 0 = 0 ∧ (∀ i, dir (e i) F 0 = targetAxis m i) ∧
    ∀ i j, dir (e i) (dir (e j) F) 0 = normal3 (B i j)

theorem cartesian {m : ℕ} (g : Ambient) (B K L P Q R : Vec m) (H : Realized g B K L P Q R) :
    ∃ (U : Set X) (F : X → Vec (m+3)), Slice (entry g) (second B K L P Q R) F U := by
  obtain ⟨S,G,os,z,ga,_,iso,g₀,space,time,hess,mix,tt⟩ := H
  let V := toZ ⁻¹' S
  let F := G ∘ toZ
  have ov : IsOpen V := os.preimage toZ.continuous
  have vz : 0 ∈ V := show toZ 0 ∈ S from toZ.map_zero.symm ▸ z
  have fa (p) (hp : p ∈ V) : AnalyticAt ℝ F p := (ga (toZ p) hp).comp (toZ.analyticAt p)
  have d (i) (p) (hp : p ∈ V) : dir (e i) F p = dir (axis3 i) G (toZ p) := by
    rw [show F = G ∘ toZ from rfl,dir_comp_linear toZ (ga _ hp).differentiableAt,toZ_basis]
  have d₀ (i) : dir (e i) F 0 = targetAxis m i := by
    rw [d i 0 vz,map_zero]
    fin_cases i
    · exact space 0
    · exact space 1
    · exact time
  have dd (i j) : dir (e i) (dir (e j) F) 0 = dir (axis3 i) (dir (axis3 j) G) 0 := by
    have hz : AnalyticAt ℝ G (toZ 0) := by simpa using ga 0 z
    have a := dir_congr ov (d j) (e i) vz
    have b := dir_comp_linear toZ (dirA hz (axis3 j)).differentiableAt (e i)
    exact a.trans (by simpa only [toZ_basis,map_zero] using b)
  have inj : Function.Injective (fderiv ℝ F 0) := by
    have hg : DifferentiableAt ℝ G (toZ 0) := by simpa using (ga 0 z).differentiableAt
    rw [show F = G ∘ toZ from rfl,fderiv_comp _ hg toZ.differentiableAt,toZ.fderiv,map_zero]
    exact (LongThreeRealization.differential_injective space time).comp toZ_injective
  obtain ⟨U,sub,ou,uz,embed⟩ := Schlafli.FourConformalLocal.embedding_near ov vz
    (fun p hp => (fa p hp).contDiffAt.contDiffWithinAt) inj
  refine ⟨U,F,ou,uz,fun p hp => fa p (sub hp),embed,?_,by simpa [F] using g₀,d₀,?_⟩
  · intro p hp i j
    rw [d i p (sub hp),d j p (sub hp)]
    have h := iso (toZ p) (sub hp)
    fin_cases i <;> fin_cases j
    · exact h.2.2 0 0
    · exact h.2.2 0 1
    · exact h.2.1 0
    · exact h.2.2 1 0
    · exact h.2.2 1 1
    · exact h.2.1 1
    · exact (dotProduct_comm _ _).trans (h.2.1 0)
    · exact (dotProduct_comm _ _).trans (h.2.1 1)
    · exact h.1
  · intro i j
    rw [dd]
    fin_cases i <;> fin_cases j
    · exact hess 0 0
    · exact hess 0 1
    · exact mix 0
    · exact hess 1 0
    · exact hess 1 1
    · exact mix 1
    · exact (swap (ga 0 z).contDiffAt t (sp 0)).trans (mix 0)
    · exact (swap (ga 0 z).contDiffAt t (sp 1)).trans (mix 1)
    · exact tt

end
end Conformal49.LongThreeCartesian
