import Schlafli.SeeleyFundamental
import Schlafli.SeeleySmoothCube
import Schlafli.TorusPhysicalNorm

namespace Schlafli.SeeleyNewtonTorus
open Set Filter Function SeeleyCube NewtonTorusSmoothing PhysicalMixedEnergy
open scoped Topology
noncomputable section
attribute [local instance] Real.fact_zero_lt_one

def inside (f : P → ℂ) := ∀ (x : P) (i : Fin 3), x i ≤ -1/4 ∨ 1/4 ≤ x i → f x=0
def tile (f : P → ℂ) (z : Torus) := (∏ i : Fin 3, gate (z i)) • f (fun i => coordinate (z i))

theorem tile_cont (f : P → ℂ) (hf : Continuous f) : Continuous (tile f) :=
  (continuous_finset_prod _ (fun i _ => continuous_gate.comp (continuous_apply i))).smul
    (hf.comp (continuous_pi fun i => continuous_coordinate.comp (continuous_apply i)))

theorem tile_cell (f : P → ℂ) (supp : inside f) {x : P} (h : x ∈ cell) :
    tile f (NewtonPhysicalBounds.descend x) = f x := by
  have g (i : Fin 3) : gate (NewtonPhysicalBounds.descend x i)=window (x i) := AddCircle.liftIco_coe_apply (h i)
  have c (i : Fin 3) : coordinate (NewtonPhysicalBounds.descend x i)=wide (x i)*x i := AddCircle.liftIco_coe_apply (h i)
  by_cases broad : ∀ i, x i ∈ Icc (-(3:ℝ)/8) (3/8)
  · have eq : (fun i => coordinate (NewtonPhysicalBounds.descend x i)) = x := by
      funext i; rw [c,wide_one _ (broad i),one_mul]
    rw [tile,eq]
    by_cases narrow : ∀ i, x i ∈ Icc (-(1:ℝ)/4) (1/4)
    · rw [Finset.prod_eq_one (fun i _ => (g i).trans (window_eq_one _ (narrow i))),one_smul]
    · push_neg at narrow; obtain ⟨i,hi⟩ := narrow
      have z : f x=0 := supp _ i (by by_contra! a; exact hi ⟨a.1.le,a.2.le⟩)
      rw [z,smul_zero]
  · push_neg at broad; obtain ⟨i,hi⟩ := broad
    have side : x i ≤ -3/8 ∨ 3/8 ≤ x i := by by_contra! a; exact hi ⟨a.1.le,a.2.le⟩
    rw [tile,Finset.prod_eq_zero (Finset.mem_univ i) ((g i).trans (window_eq_zero _ side)),zero_smul]
    exact (supp x i (side.imp (fun a=>by linarith) (fun a=>by linarith))).symm

theorem cellRep (z : Torus) : ∃ x ∈ cell, NewtonPhysicalBounds.descend x=z := by
  let x : P := fun i => (AddCircle.equivIco (1:ℝ) (-1/2) (z i)).val
  refine ⟨x,fun i => (AddCircle.equivIco (1:ℝ) (-1/2) (z i)).property,?_⟩
  funext i; exact (AddCircle.equivIco (1:ℝ) (-1/2)).symm_apply_apply (z i)

private theorem translated (x : P) (j : Fin 3) (r : ℝ) :
    NewtonPhysicalBounds.descend (update x j (x j+r)) =
      shift j r + NewtonPhysicalBounds.descend x := by
  funext i; by_cases eq : i=j
  · subst i; simp [NewtonPhysicalBounds.descend,shift,add_comm]
  · simp [NewtonPhysicalBounds.descend,shift,update_of_ne eq,Pi.single_eq_of_ne eq]

private theorem periodMove (x : P) (j : Fin 3) (r : ℝ) :
    NewtonPhysicalBounds.descend (update x j (r+1))=NewtonPhysicalBounds.descend (update x j r) := by
  funext i; by_cases eq : i=j
  · subst i; simp [NewtonPhysicalBounds.descend]
  · simp [NewtonPhysicalBounds.descend,update_of_ne eq]

private theorem mem_cell_update {x : P} (hc : x ∈ cell) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ico (-(1:ℝ)/2) (-1/2+1)) : update x j t ∈ cell := by
  intro i; by_cases h : i=j
  · subst i; simpa using ht
  · simpa [update_of_ne h] using hc i

theorem tile_derivative_zero (f g : P → ℂ) (hf : inside f) (hg : inside g) (j : Fin 3)
    (d : ∀ x t, HasDerivAt (fun s => f (update x j s)) (g (update x j t)) t)
    (z : Torus) : HasDerivAt (fun r => tile f (shift j r + z)) (tile g z) 0 := by
  obtain ⟨x,hx,rfl⟩ := cellRep z
  rw [tile_cell _ hg hx]
  have rep (r : ℝ) := translated x j r
  by_cases edge : x j= -1/2
  · rw [hg x j (Or.inl (by rw [edge]; norm_num))]
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (show -(1:ℝ)/16 < 0 by norm_num) (show (0:ℝ)<1/16 by norm_num)] with r hr
    rw [← rep]
    by_cases pos : 0 ≤ r
    · have h := mem_cell_update hx j (t:=x j+r) ⟨by linarith [edge],by linarith [edge,hr.2]⟩
      rw [tile_cell _ hf h]; apply hf _ j; left; rw [update_self]; linarith [edge,hr.2]
    · rw [← periodMove x j (x j+r)]
      have h := mem_cell_update hx j (t:=x j+r+1) ⟨by linarith [edge,hr.1],by linarith [edge]⟩
      rw [tile_cell _ hf h]; apply hf _ j; right; rw [update_self]; linarith [edge,hr.1]
  · have hleft := lt_of_le_of_ne (hx j).1 (Ne.symm edge)
    have q : HasDerivAt (fun r : ℝ => x j+r) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add (x j)
    have hd := (d x (x j+0)).scomp (0:ℝ) q
    simp only [add_zero,update_eq_self,one_smul] at hd
    apply hd.congr_of_eventuallyEq
    have hn : ∀ᶠ r : ℝ in 𝓝 0, x j+r ∈ Ioo (-(1:ℝ)/2) (-1/2+1) := by
      apply (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      simpa using Ioo_mem_nhds hleft (hx j).2
    filter_upwards [hn] with r hr
    rw [← rep,tile_cell _ hf (mem_cell_update hx j ⟨hr.1.le,hr.2⟩)]; rfl

#print axioms tile_derivative_zero
end
end Schlafli.SeeleyNewtonTorus
