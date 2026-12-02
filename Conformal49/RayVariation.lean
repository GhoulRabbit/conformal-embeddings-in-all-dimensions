import Conformal49.PhaseCoordinates
import Schlafli.DirectionalJetWords

/-! The first variation of the canonical one-form along the characteristic ray family. -/
namespace Conformal49.RayVariation

open Set Filter Matrix Schlafli Schlafli.FourDimReconstruction Schlafli.FourSymbolStability
open Schlafli.DirectionalJetWords (dir dir_congr dir_smooth swap)
open ReferenceRays (PhaseSpace field)
open PhaseRays (energy)
open scoped Topology ContDiff

noncomputable section
abbrev Parameters := ℝ × E

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem dot_smooth {S : Set D} {a b : D → E}
    (ha : ContDiffOn ℝ ord a S) (hb : ContDiffOn ℝ ord b S) :
    ContDiffOn ℝ ord (fun z => a z ⬝ᵥ b z) S :=
  ContDiffOn.sum fun i _ => (contDiffOn_pi.mp ha i).mul (contDiffOn_pi.mp hb i)

theorem dir_dot {a b : D → E} {z : D} (ha : DifferentiableAt ℝ a z)
    (hb : DifferentiableAt ℝ b z) (v : D) :
    dir v (fun w => a w ⬝ᵥ b w) z = dir v a z ⬝ᵥ b z + a z ⬝ᵥ dir v b z := by
  let π (i : Fin 4) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i
  have da (i : Fin 4) := (π i).hasFDerivAt.comp z ha.hasFDerivAt
  have db (i : Fin 4) := (π i).hasFDerivAt.comp z hb.hasFDerivAt
  let A (i : Fin 4) := fun y => a y i * b y i
  have h (i : Fin 4) : HasFDerivAt (A i) _ z := (da i).mul (db i)
  have all := HasFDerivAt.sum (u := Finset.univ) (fun i _ => h i)
  change fderiv ℝ (fun y => ∑ i, A i y) z v = _
  rw [all.fderiv,ContinuousLinearMap.sum_apply]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change a z i * dir v b z i + b z i * dir v a z i = _
  ring

/-- Write the differential of the Hamiltonian in terms of its two Hamilton equations. -/
theorem differential_hamiltonian (H : PhaseSpace → ℝ) (p : PhaseSpace) (x k : E) :
    fderiv ℝ H p (x,k) = -((field H p).2 ⬝ᵥ x) + (field H p).1 ⬝ᵥ k := by
  let D := fderiv ℝ H p
  have dec : (x,k) = ∑ i : Fin 4, (x i • (unitVector i,(0:E)) + k i • ((0:E),unitVector i)) := by
    ext1
    · ext j; simp [Prod.fst_sum,Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]
    · ext j; simp [Prod.snd_sum,Finset.sum_apply,unitVector,Pi.smul_apply,smul_eq_mul]
  change D (x,k) = _
  rw [dec,map_sum]
  simp only [map_add,map_smul,smul_eq_mul,field,dotProduct,neg_mul,Finset.sum_neg_distrib,neg_neg,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [D]
  ring

private theorem dir_zero_of_eq {S : Set D} (so : IsOpen S) {f : D → ℝ}
    (h : ∀ z ∈ S, f z = 0) {z : D} (hz : z ∈ S) (v : D) : dir v f z = 0 := by
  have e := dir_congr (g := fun _ => (0:ℝ)) so h v hz
  simpa only [dir,fderiv_const,ContinuousLinearMap.zero_apply] using e

private theorem dir_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Parameters → F} {z : Parameters} (df : DifferentiableAt ℝ f z) :
    HasDerivAt (fun s : ℝ => f (s,z.2)) (dir (1,0) f z) z.1 := by
  have incl := (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact df.hasFDerivAt.comp_hasDerivAt_of_eq z.1 incl (Prod.eta z)

private theorem spatial_initial {B : Set E} (bo : IsOpen B) {y : E} (hy : y ∈ B)
    {R : Parameters → E} (dr : DifferentiableAt ℝ R (0,y))
    (initial : ∀ q ∈ B, R (0,q) = q) (v : E) : dir (0,v) R (0,y) = v := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have eqn : (fun q : E => q) =ᶠ[𝓝 y] (fun q => R (0,q)) := by
    filter_upwards [bo.mem_nhds hy] with q hq
    exact (initial q hq).symm
  have h := ((dr.hasFDerivAt.comp y L.hasFDerivAt).congr_of_eventuallyEq eqn).unique (hasFDerivAt_id y)
  exact congrArg (fun d : E →L[ℝ] E => d v) h

/-- The time component vanishes and the transverse variation pairs with the
initial momentum. No exactness of the transported momentum is assumed. -/
theorem pairing {Ω B : Set E} (op : IsOpen Ω) (bo : IsOpen B) {G : E → W}
    (hg : ContDiffOn ℝ ord G Ω) (piv : ∀ x ∈ Ω, (pivot G x).det ≠ 0)
    {T : ℝ} (ht : 0 < T) {ray : Parameters → PhaseSpace} {P : E → X}
    (sr : ContDiffOn ℝ ord ray (Ioo (-T) T ×ˢ B))
    (init : ∀ y ∈ B, ray (0,y) = (y,P y))
    (sol : ∀ y ∈ B, ∀ t ∈ Ioo (-T) T, (ray (t,y)).1 ∈ Ω ∧ energy G (ray (t,y)) = 0 ∧
      HasDerivAt (fun s : ℝ => ray (s,y)) (field (energy G) (ray (t,y))) t) :
    ∀ z ∈ Ioo (-T) T ×ˢ B, ∀ (s : ℝ) (v : E),
      (ray z).2 ⬝ᵥ dir (s,v) (fun u => (ray u).1) z = P z.2 ⬝ᵥ v := by
  let S := Ioo (-T) T ×ˢ B
  let e : Parameters := (1,0)
  let R (z : Parameters) := (ray z).1
  let K (z : Parameters) := (ray z).2
  let H := energy G
  have so : IsOpen S := isOpen_Ioo.prod bo
  have sR : ContDiffOn ℝ ord R S := contDiffOn_fst.comp sr (fun _ _ => mem_univ _)
  have sK : ContDiffOn ℝ ord K S := contDiffOn_snd.comp sr (fun _ _ => mem_univ _)
  have reg {z : Parameters} (hz : z ∈ S) := (sr.contDiffAt (so.mem_nhds hz)).differentiableAt (by simp [ord])
  have regR {z : Parameters} (hz : z ∈ S) := (sR.contDiffAt (so.mem_nhds hz)).differentiableAt (by simp [ord])
  have regK {z : Parameters} (hz : z ∈ S) := (sK.contDiffAt (so.mem_nhds hz)).differentiableAt (by simp [ord])
  have works {z : Parameters} (hz : z ∈ S) := sol z.2 hz.2 z.1 hz.1
  have dR (z : Parameters) (hz : z ∈ S) (v : Parameters) : dir v R z = (dir v ray z).1 :=
    congrArg (fun d : Parameters →L[ℝ] E => d v) (reg hz).hasFDerivAt.fst.fderiv
  have dK (z : Parameters) (hz : z ∈ S) (v : Parameters) : dir v K z = (dir v ray z).2 :=
    congrArg (fun d : Parameters →L[ℝ] E => d v) (reg hz).hasFDerivAt.snd.fderiv
  have time (z : Parameters) (hz : z ∈ S) : dir e ray z = field H (ray z) :=
    (dir_time (reg hz)).unique (works hz).2.2
  have action (z : Parameters) (hz : z ∈ S) : K z ⬝ᵥ dir e R z = 0 := by
    rw [dR z hz,time z hz,PhaseCoordinates.position_speed op hg piv (works hz).1,dotProduct_comm]
    have zero : H (ray z) = 0 := (works hz).2.1
    exact (FourHamiltonSpeed.euler _ _).trans (by change 4 * H (ray z) = 0; rw [zero,mul_zero])
  have hH : ContDiffOn ℝ ord H (Ω ×ˢ univ) := moving_determinant_smooth op hg piv
  have balance (z : Parameters) (hz : z ∈ S) (v : Parameters) :
      dir e K z ⬝ᵥ dir v R z = dir v K z ⬝ᵥ dir e R z := by
    have dh := (hH.contDiffAt ((op.prod isOpen_univ).mem_nhds ⟨(works hz).1,mem_univ _⟩)).differentiableAt (by simp [ord])
    have d := dh.hasFDerivAt.comp z (reg hz).hasFDerivAt
    have dz := dir_zero_of_eq (f := H ∘ ray) so (fun _ h => (works h).2.1) hz v
    change fderiv ℝ (H ∘ ray) z v = 0 at dz
    rw [d.fderiv] at dz
    have spec := differential_hamiltonian H (ray z) (dir v ray z).1 (dir v ray z).2
    rw [Prod.eta] at spec
    change fderiv ℝ H (ray z) (dir v ray z) = 0 at dz
    rw [dz] at spec
    rw [dK z hz,dR z hz,dK z hz,dR z hz,time z hz,dotProduct_comm (dir v ray z).2]
    linarith only [spec]
  have derivative (z : Parameters) (hz : z ∈ S) (v : Parameters) :
      dir e (fun u => K u ⬝ᵥ dir v R u) z = 0 := by
    have dreg (a : Parameters) := ((dir_smooth so sR a).contDiffAt (so.mem_nhds hz)).differentiableAt (by simp [ord])
    have d := dir_zero_of_eq so action hz v
    rw [dir_dot (regK hz) (dreg e)] at d
    rw [dir_dot (regK hz) (dreg v),balance z hz v,swap (sR.contDiffAt (so.mem_nhds hz)) e v]
    exact d
  have h0 : (0:ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr ht,ht⟩
  intro z hz s v
  let F (u : Parameters) := K u ⬝ᵥ dir (0,v) R u
  have smoothF : ContDiffOn ℝ ord F S := dot_smooth sK (dir_smooth so sR _)
  have along (t : ℝ) (h : t ∈ Ioo (-T) T) : HasDerivAt (fun q => F (q,z.2)) 0 t := by
    have loc : (t,z.2) ∈ S := ⟨h,hz.2⟩
    exact (dir_time ((smoothF.contDiffAt (so.mem_nhds loc)).differentiableAt (by simp [ord]))).congr_deriv (derivative _ loc _)
  have const := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t h => (along t h).differentiableAt.differentiableWithinAt) (fun t h => (along t h).deriv) hz.1 h0
  have initialR (q : E) (h : q ∈ B) : R (0,q) = q := congrArg Prod.fst (init q h)
  have at0 := spatial_initial bo hz.2 (regR (show ((0:ℝ),z.2) ∈ S from ⟨h0,hz.2⟩)) initialR v
  have start : K (0,z.2) = P z.2 := congrArg Prod.snd (init _ hz.2)
  change F z = F (0,z.2) at const
  have part : K z ⬝ᵥ dir (0,v) R z = P z.2 ⬝ᵥ v := by
    change F z = _; rw [const]; change K (0,z.2) ⬝ᵥ dir (0,v) R (0,z.2) = _; rw [at0,start]
  have split : (s,v) = s • e + (0,v) := by ext <;> simp [e]
  change K z ⬝ᵥ fderiv ℝ R z (s,v) = _
  rw [split,map_add,map_smul,dotProduct_add,dotProduct_smul]
  change s * (K z ⬝ᵥ dir e R z) + K z ⬝ᵥ dir (0,v) R z = _
  rw [action z hz,part,mul_zero,zero_add]

end
end Conformal49.RayVariation
