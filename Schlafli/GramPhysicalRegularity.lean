import Schlafli.GeometricGramAngular
import Schlafli.GeometricFourierControl

namespace Schlafli.GramPhysicalRegularity
open GeometricGramAngular EllipticDirectionControl GeometricFourierControl FrequencyGain
open ThreeMovingGeometry ThreePolynomialEnergy
open scoped ContDiff
noncomputable section

def lifted (D : Fin 2 → PrincipalBridge.Torus → Mat) (x y : ℝ) : Matrices := fun a => D a (x,y)

private theorem lift_smooth_entry (D : Fin 2 → PrincipalBridge.Torus → Mat)
    (h : ContDiff ℝ ∞ (lifted D).uncurry) (p : Index) (d : Direction) :
    ContDiff ℝ ∞ (gramEntry D p d).uncurry := by
  apply smooth_entry ((lifted D).uncurry) (fun _ => d) ∞ _ contDiff_const
  intro a b c
  exact (contDiff_apply ℝ ℝ c).comp ((contDiff_apply ℝ _ b).comp ((contDiff_apply ℝ _ a).comp h))

private theorem enlarge {f : Direction → ℂ} {L C : ℝ} (h : AngularBound f L) (lc : L ≤ C) :
    AngularBound f C := fun d hd => ⟨(h d hd).1, (h d hd).2.trans lc⟩

/-- One set of compact fourth jets gives both of the geometric periodic
field hypotheses in of_reference for every time, position and unit direction.
The x and y jets belong to the same K, so the choice of C is independent of
the time and the coordinate slice. -/
theorem periodic_gram {T : Type*} (I : Set T) (D : T → Fin 2 → PrincipalBridge.Torus → Mat)
    (smooth : ∀ t ∈ I, ContDiff ℝ ∞ (lifted (D t)).uncurry)
    (K : Set (Jets 4)) (hK : IsCompact K)
    (jets : ∀ t ∈ I, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      derivatives 4 (fun u => lifted (D t) u y) x ∈ K ∧
      derivatives 4 (fun u => lifted (D t) x u) y ∈ K) (p : Index) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ I, ∀ d ∈ directions, PeriodicFour (gramEntry (D t) p d) C) ∧
      (∀ t ∈ I, ∀ d ∈ directions, ∀ e ∈ directions,
        PeriodicFour (fun x y => gramEntry (D t) p d x y - gramEntry (D t) p e x y) (C*‖d-e‖)) := by
  let K₀ : Set Matrices := (fun U : Jets 4 => U 0) '' K
  have compact : IsCompact K₀ := hK.image (continuous_apply _)
  obtain ⟨C₀, hc₀, bounds₀⟩ := compact_matrix_bound K₀ compact p.1 p.2
  obtain ⟨C₄, _, bounds₄⟩ := compact_jet_bound 4 K hK p.1 p.2
  let C := max C₀ C₄
  have le₀ : C₀ ≤ C := le_max_left _ _
  have le₄ : C₄ ≤ C := le_max_right _ _
  have at₀ (t) (ht : t ∈ I) (x : ℝ) (hx : x ∈ Set.Icc 0 1) (y : ℝ) (hy : y ∈ Set.Icc 0 1) :=
    bounds₀ (lifted (D t) x y) (show lifted (D t) x y ∈ K₀ from
      ⟨_,(jets t ht x hx y hy).1,by simp [derivatives]⟩)
  have atX (t) (ht : t ∈ I) (x : ℝ) (hx : x ∈ Set.Icc 0 1) (y : ℝ) (hy : y ∈ Set.Icc 0 1) :=
    bounds₄ (fun u => lifted (D t) u y) x ((smooth t ht).comp (contDiff_id.prodMk contDiff_const))
      (jets t ht x hx y hy).1
  have atY (t) (ht : t ∈ I) (x : ℝ) (hx : x ∈ Set.Icc 0 1) (y : ℝ) (hy : y ∈ Set.Icc 0 1) :=
    bounds₄ (fun u => lifted (D t) x u) y ((smooth t ht).comp (contDiff_const.prodMk contDiff_id))
      (jets t ht x hx y hy).2
  have reg (t) (ht : t ∈ I) (d) (hd : d ∈ directions) : PeriodicFour (gramEntry (D t) p d) C := by
    have hb : d ∈ Metric.closedBall (0 : Direction) 1 := by
      change ThreeSymbol.lengthSq d.1 d.2 = 1 at hd
      simpa [Metric.mem_closedBall,dist_zero_right,GeometricFourierPencil.radius,hd] using norm_le_radius d
    refine ⟨(lift_smooth_entry _ (smooth t ht) p d).of_le
      (show ((4 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from
        WithTop.coe_le_coe.mpr le_top), ?_, ?_,
      fun x hx y hy => ((at₀ t ht x hx y hy).2 _ hb).trans le₀,
      fun y hy x hx => ((atX t ht x hx y hy).2 _ hb).trans le₄,
      fun x hx y hy => ((atY t ht x hx y hy).2 _ hb).trans le₄⟩
    · intro y x
      simp only [gramEntry, AddCircle.coe_add_period]
    · intro x y
      simp only [gramEntry, AddCircle.coe_add_period]
  refine ⟨C,hc₀.trans le₀,reg,?_⟩
  intro t ht d hd e he
  exact periodic_difference_of_angular_derivatives _ C C (reg t ht)
    (fun x hx y hy => enlarge (at₀ t ht x hx y hy).1 le₀)
    (fun x hx y hy => enlarge (atX t ht x hx y hy).1 le₄)
    (fun x hx y hy => enlarge (atY t ht x hx y hy).1 le₄) d e hd he

#print axioms periodic_gram
end
end Schlafli.GramPhysicalRegularity
