import Conformal49.FormalCauchy

/-! The ten-by-ten initial time matrix is regular under the existing
nine-by-nine slice condition when the transverse normal velocity is nonzero. -/
namespace Conformal49.FormalCauchy
noncomputable section
open CKNormalForm (I A Y time spatial)
open Schlafli.FourDimAnalyticSlice (part sliceMatrix)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def positions (f : Fin 8 → X → ℝ) (b : X → ℝ) : Fields :=
  Fin.lastCases b (Fin.lastCases 0 f)

def velocities (v : Fin 8 → X → ℝ) (r bt : X → ℝ) : Fields :=
  Fin.lastCases bt (Fin.lastCases r v)

def keepRow (i : Fin 9) : Fin 10 :=
  Fin.addCases (motive := fun _ => Fin 10) (fun a : Fin 3 => a.castAdd 7)
    (fun s : Fin 6 => Fin.natAdd 4 s) i

def sliceInput (g : MetricSeries) (a b : A) : X → ℝ := g (spatial a) (spatial b) 0

private theorem zero_of_kernel {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    (hs : S.det ≠ 0) (z : Fin m → ℝ) (hz : S.mulVec z = 0) : z = 0 := by
  by_contra hn
  exact hs (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hn,hz⟩)

/-- Insert a transverse column with its sole pivot in row three; the last
column of the retained minor may have any nonzero scalar normalization. -/
theorem regular_from_minor (M : Matrix (Fin 10) (Fin 10) ℝ)
    (S : Schlafli.FourDimAnalyticSlice.Square) (hs : S.det ≠ 0)
    (t : ℝ) (ht : t ≠ 0)
    (hc : ∀ i (k : Fin 8), M (keepRow i) k.castSucc.castSucc = S i k.castSucc)
    (hz : ∀ i, M (keepRow i) (Fin.last 8).castSucc = 0)
    (hb : ∀ i, M (keepRow i) (Fin.last 9) = S i (Fin.last 8)*t)
    (hr : M 3 (Fin.last 8).castSucc ≠ 0) : M.det ≠ 0 := by
  intro he
  obtain ⟨w,hw,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let z : Fin 9 → ℝ := Fin.lastCases (t*w (Fin.last 9))
    (fun k : Fin 8 => w k.castSucc.castSucc)
  have hsz : S.mulVec z = 0 := by
    funext i
    have h := congrFun hm (keepRow i)
    change (∑ k, M (keepRow i) k * w k) = 0 at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [hc,hz,hb,zero_mul,add_zero] at h
    change (∑ c, S i c * z c) = 0
    rw [Fin.sum_univ_castSucc]
    simp only [z, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [mul_assoc] at h
    exact h
  have z0 := zero_of_kernel S hs z hsz
  have first8 (k : Fin 8) : w k.castSucc.castSucc = 0 := by
    simpa only [z, Fin.lastCases_castSucc, Pi.zero_apply] using congrFun z0 k.castSucc
  have last : w (Fin.last 9) = 0 := by
    have h : t*w (Fin.last 9) = 0 := by
      simpa only [z, Fin.lastCases_last, Pi.zero_apply] using congrFun z0 (Fin.last 8)
    exact (mul_eq_zero.mp h).resolve_left ht
  have middle : w (Fin.last 8).castSucc = 0 := by
    have h := congrFun hm 3
    change (∑ k, M 3 k * w k) = 0 at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [first8,last,mul_zero,Finset.sum_const_zero,zero_add,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  apply hw
  funext i
  induction i using Fin.lastCases with
  | last => exact last
  | cast k =>
    induction k using Fin.lastCases with
    | last => exact middle
    | cast j => exact first8 j

private theorem part_zero (a : A) : part a (0 : X → ℝ) = 0 := by
  funext x
  simp [part]

private theorem time_row (g : MetricSeries) (u w : Fields) (x : X) (k : Fin 9) :
    mat g (initial u w) 0 x 3 k.castSucc = w k.castSucc x := by
  have htop : (3 : Fin 10).val < 4 := by decide
  have htime : ¬ (3 : Fin 4).val < 3 := by decide
  have hctime : ¬ (3 : Fin 10).val < 3 := by decide
  simp [mat,rowExpr,eval,anyDeriv,field,dTime,initial,k.isLt,htop,htime,hctime]

/-- An eight-component slice immersion supplies the first eight position
coordinates. The ninth vanishes on the slice and has transverse velocity r.
The tenth coordinate is the conformal factor. -/
theorem initial_matrix_of_slice (g : MetricSeries) (f v : Fin 8 → X → ℝ)
    (b r bt : X → ℝ) (x : X) (hs : (sliceMatrix f (sliceInput g) x).det ≠ 0)
    (hr : r x ≠ 0) :
    (mat g (initial (positions f b) (velocities v r bt)) 0 x).det ≠ 0 := by
  let M := mat g (initial (positions f b) (velocities v r bt)) 0 x
  let S := sliceMatrix f (sliceInput g) x
  have top (a : Fin 3) (k : Fin 9) :
      M (a.castAdd 7) k.castSucc = part a (positions f b k.castSucc) x := by
    have h4 : a.val < 4 := by have := a.isLt; omega
    simp [M,mat,rowExpr,eval,anyDeriv,field,initial,a.isLt,k.isLt,h4]
  have topLast (a : Fin 3) : M (a.castAdd 7) (Fin.last 9) = 0 := by
    have h4 : a.val < 4 := by have := a.isLt; omega
    simp [M,mat,rowExpr,eval,h4,show ¬ ((9 : Fin 10) : ℕ) < 9 by decide]
  have bottom (s : Fin 6) (k : Fin 9) :
      M (Fin.natAdd 4 s) k.castSucc =
        part (Schlafli.FourDimSeed.slots s).1 (part (Schlafli.FourDimSeed.slots s).2 (positions f b k.castSucc)) x := by
    simp [M,mat,rowExpr,eval,field,initial,k.isLt]
  have bottomLast (s : Fin 6) :
      M (Fin.natAdd 4 s) (Fin.last 9) =
      (sliceInput g (Schlafli.FourDimSeed.slots s).1 (Schlafli.FourDimSeed.slots s).2 x)/2 := by
    simp [M,mat,rowExpr,eval,sliceInput,one_div,mul_comm,div_eq_mul_inv,
      show ¬ ((9 : Fin 10) : ℕ) < 9 by decide]
  have hc (i : Fin 9) (k : Fin 8) : M (keepRow i) k.castSucc.castSucc = S i k.castSucc := by
    induction i using Fin.addCases (m := 3) (n := 6) with
    | left a => simp [keepRow,top,positions,S,sliceMatrix,a.isLt,k.isLt]
    | right s => simp [keepRow,bottom,positions,S,sliceMatrix,k.isLt]
  have hz (i : Fin 9) : M (keepRow i) (Fin.last 8).castSucc = 0 := by
    induction i using Fin.addCases (m := 3) (n := 6) with
    | left a => simp only [keepRow,Fin.addCases_left,top,positions,Fin.lastCases_castSucc,Fin.lastCases_last,part_zero,Pi.zero_apply]
    | right s => simp only [keepRow,Fin.addCases_right,bottom,positions,Fin.lastCases_castSucc,Fin.lastCases_last,part_zero,Pi.zero_apply]
  have hb (i : Fin 9) : M (keepRow i) (Fin.last 9) = S i (Fin.last 8)/2 := by
    induction i using Fin.addCases (m := 3) (n := 6) with
    | left a =>
      simp [keepRow,S,sliceMatrix,a.isLt,show ¬ ((8 : Fin 9) : ℕ) < 8 by decide]
      exact topLast a
    | right s =>
      simp [keepRow,S,sliceMatrix,show ¬ ((8 : Fin 9) : ℕ) < 8 by decide]
      exact bottomLast s
  have pivot : M 3 (Fin.last 8).castSucc = r x := by
    simpa only [M, velocities, Fin.lastCases_castSucc, Fin.lastCases_last] using
      time_row g (positions f b) (velocities v r bt) x (Fin.last 8)
  exact regular_from_minor (mat g (initial (positions f b) (velocities v r bt)) 0 x)
    (sliceMatrix f (sliceInput g) x) hs (2:ℝ)⁻¹ (by norm_num) hc hz
    (by simpa only [div_eq_mul_inv] using hb) (fun hzero => hr (pivot.symm.trans hzero))

end
end Conformal49.FormalCauchy
