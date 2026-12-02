import Conformal49.ReferenceFourEvolution

namespace Conformal49.ReferenceFourSliceRows
noncomputable section
open Set Filter LongGram LongThreeCartesian
open ReferenceSliceMatrix (fields upper lower head)
open ReferenceFourEvolution (Data gamma mix tt)
open CKFirstOrder (tangentialMetric)
open Schlafli.FourDimAnalyticSlice (sliceMatrix sliceRhs Nine)
open Schlafli.FourDimSeed (slots)
open Schlafli.DirectionalJetWords (dir swap)
open scoped Topology ContDiff

theorem row_upper {F : X → Vec 8} {x : X} (g : Fin 3 → Fin 3 → X → ℝ) (an : AnalyticAt ℝ F x)
    (v : Nine) (i : Fin 3) : (sliceMatrix (fields F) g x).mulVec v (upper i) = dir (e i) F x ⬝ᵥ head v := by
  change ∑ k, sliceMatrix (fields F) g x (upper i) k * v k = _
  rw [Fin.sum_univ_castSucc]
  have hr : (upper i).val < 3 := i.isLt
  have l (k : Fin 8) : k.castSucc.val < 8 := k.isLt
  simp only [sliceMatrix,dif_pos hr,dif_pos (l _),dif_neg (show ¬ (Fin.last 8).val < 8 by decide),zero_mul,add_zero]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * v k.castSucc) (ReferenceSliceMatrix.first an i k)

theorem row_lower {F : X → Vec 8} {x : X} (g : Fin 3 → Fin 3 → X → ℝ) (an : AnalyticAt ℝ F x)
    (v : Nine) (s : Fin 6) : (sliceMatrix (fields F) g x).mulVec v (lower s) =
      dir (e (slots s).1) (dir (e (slots s).2) F) x ⬝ᵥ head v + g (slots s).1 (slots s).2 x * v (Fin.last 8) := by
  change ∑ k, sliceMatrix (fields F) g x (lower s) k * v k = _
  rw [Fin.sum_univ_castSucc]
  have hr : ¬(lower s).val < 3 := by change ¬s.val + 3 < 3; omega
  have idx (h : (lower s).val-3 < 6) : (⟨(lower s).val-3,h⟩ : Fin 6) = s := by
    apply Fin.ext; change s.val+3-3=s.val; omega
  have l (k : Fin 8) : k.castSucc.val < 8 := k.isLt
  simp only [sliceMatrix,dif_neg hr,dif_pos (l _),dif_neg (show ¬ (Fin.last 8).val < 8 by decide),idx]
  apply congrArg (· + _)
  exact Finset.sum_congr rfl fun k _ => congrArg (· * v k.castSucc) (ReferenceSliceMatrix.second' an _ _ k)

theorem rhs_upper (f : Fin 3 → X → ℝ) (G : Fin 3 → Fin 3 → X → ℝ) (x : X) (i : Fin 3) :
    sliceRhs f G x (upper i) = f i x := by
  unfold sliceRhs
  rw [dif_pos (show (upper i).val<3 from i.isLt)]
  rfl
theorem rhs_lower (f : Fin 3 → X → ℝ) (G : Fin 3 → Fin 3 → X → ℝ) (x : X) (s : Fin 6) :
    sliceRhs f G x (lower s) = G (slots s).1 (slots s).2 x := by
  have h : ¬(lower s).val < 3 := by change ¬s.val+3<3; omega
  have idx (h : (lower s).val-3 < 6) : (⟨(lower s).val-3,h⟩ : Fin 6) = s := by
    apply Fin.ext; change s.val+3-3=s.val; omega
  simp only [sliceRhs,dif_neg h,idx]

theorem slice_eqs {g : CKFirstOrder.Metric} (sym : ∀ i j, g i j = g j i) {F : X → Vec 8} {v : X → Nine} {r V}
    (D : Data g F v r V) {x : X} (hx : x∈V) :
    (∀ i, dir (e i) F x ⬝ᵥ head (v x) = mix g i x) ∧
    ∀ i j, dir (e i) (dir (e j) F) x ⬝ᵥ head (v x) + tangentialMetric g i j x * v x (Fin.last 8) = gamma g i j x := by
  have an := D.1.2.2.1 x hx
  have eqs := (D.2.2.2.2 x hx).2.1
  refine ⟨fun i => (row_upper _ an (v x) i).symm.trans ((congrFun eqs (upper i)).trans (rhs_upper _ _ _ _)),?_⟩
  intro i j
  let row (p : Fin 3 × Fin 3) := dir (e p.1) (dir (e p.2) F) x ⬝ᵥ head (v x) +
    tangentialMetric g p.1 p.2 x * v x (Fin.last 8) - gamma g p.1 p.2 x
  have h (s : Fin 6) : row (slots s) = 0 :=
    sub_eq_zero.mpr ((row_lower _ an (v x) s).symm.trans ((congrFun eqs (lower s)).trans (rhs_lower _ _ _ _)))
  have cover : ∀ i j : Fin 3, ∃ s, slots s = (i,j) ∨ slots s = (j,i) := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have flip : row (j,i) = row (i,j) := by
    have m : tangentialMetric g j i x = tangentialMetric g i j x := congrFun (sym _ _) _
    have c : gamma g j i x = gamma g i j x := by
      simp only [gamma,ReferenceFourEvolution.trace,sym j.castSucc i.castSucc,add_comm]
    change _ ⬝ᵥ _ + tangentialMetric g j i x * _ - gamma g j i x = _
    rw [m,c,swap an.contDiffAt (e j) (e i)]
  apply sub_eq_zero.mp
  obtain ⟨s,hp|hp⟩ := cover i j
  · exact (congrArg row hp).symm.trans (h s)
  · exact flip.symm.trans ((congrArg row hp).symm.trans (h s))

end
end Conformal49.ReferenceFourSliceRows
