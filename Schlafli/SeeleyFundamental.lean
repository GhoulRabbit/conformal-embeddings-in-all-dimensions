import Schlafli.SeeleyNewtonData
namespace Schlafli.SeeleyNewtonTorus
open Set SeeleyCube NewtonTorusSmoothing
noncomputable section
attribute [local instance] Real.fact_zero_lt_one
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def centered (x : P) : P := fun i => 64*x i+1/2
def raw (f : P → E) (x : P) := cube (f ∘ chart) (centered x)
def cell : Set P := {x | ∀ i, x i ∈ Ico (-(1:ℝ)/2) (-1/2+1)}

theorem raw_zero (f : P → E) {x : P} {i : Fin 3} (h : x i ≤ -3/128 ∨ 3/128 ≤ x i) : raw f x=0 := by
  apply cube_vanishes; refine ⟨i,?_⟩; unfold centered; rcases h with a|b
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem fundamental (f : P → E) {x : P} (h : x ∈ cell) :
    periodize f (NewtonPhysicalBounds.descend x) = raw f x := by
  have g (i : Fin 3) : gate (NewtonPhysicalBounds.descend x i)=window (x i) :=
    AddCircle.liftIco_coe_apply (h i)
  have q (i : Fin 3) : coordinate (NewtonPhysicalBounds.descend x i)=wide (x i)*x i :=
    AddCircle.liftIco_coe_apply (h i)
  by_cases broad : ∀ i, x i ∈ Icc (-(3:ℝ)/8) (3/8)
  · have inv : invChart (NewtonPhysicalBounds.descend x)=centered x := by
      funext i; unfold invChart centered; rw [q,wide_one _ (broad i),one_mul]
    rw [periodize,inv]
    by_cases narrow : ∀ i, x i ∈ Icc (-(1:ℝ)/4) (1/4)
    · rw [Finset.prod_eq_one (fun i _ => (g i).trans (window_eq_one _ (narrow i))),one_smul]; rfl
    · push_neg at narrow; obtain ⟨i,hi⟩ := narrow
      have z : raw f x=0 := raw_zero f (i:=i) (by
        by_contra! a; exact hi ⟨by linarith [a.1],by linarith [a.2]⟩)
      change _ • raw f x = _; rw [z,smul_zero]
  · push_neg at broad; obtain ⟨i,hi⟩ := broad
    have side : x i ≤ -3/8 ∨ 3/8 ≤ x i := by by_contra! a; exact hi ⟨a.1.le,a.2.le⟩
    have small : x i ≤ -3/128 ∨ 3/128 ≤ x i := side.imp (fun a=>by linarith) (fun a=>by linarith)
    rw [periodize,Finset.prod_eq_zero (Finset.mem_univ i) ((g i).trans (window_eq_zero _ side)),
      zero_smul,raw_zero f small]

#print axioms fundamental
end
end Schlafli.SeeleyNewtonTorus
