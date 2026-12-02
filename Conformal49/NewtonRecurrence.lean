import Conformal49.NewtonStepBounds

/-! Quadratic recurrence for the measured error of the genuine, explicitly
chosen Fourier update. Both constants are uniform along the iteration
and over families of targets with the indicated derivative bounds. -/
namespace Conformal49.NewtonRecurrence
open Set Filter Metric PhysicalJetBounds MetricRowBounds NewtonFrame NewtonState NewtonPacket
open NewtonRawEstimates NewtonStepBounds Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000

private theorem direction_of_plain {U : Set E} (uo : IsOpen U) {f : E → W} (sf : ContDiffOn ℝ ∞ f U)
    {M : ℝ} (mn : 0 ≤ M) (cap : JetsOn U f 10 M) (i : Fin 4) :
    Bound U (directional f i) 9 1 M :=
  NewtonMetricError.first_direction uo sf le_rfl mn (GuardedJets.one.mpr cap) i

theorem recurrence (s : Frame) (A : ℕ → ℝ) (an : ∀ i, 0 ≤ A i) :
    ∃ (C : ℝ) (K : ℕ → ℝ), 0 ≤ C ∧ (∀ m, 0 ≤ K m) ∧
    ∀ (g : Target s), dataBounds s g A → ∀ (p : Packet) (n : ℕ) (P T : ℝ) (p1 : 1 ≤ P) (t1 : 1 ≤ T),
    P ≤ T → P^3 ≤ T^2 → (NewtonLocalForcing.width s.c n)⁻¹ ≤ P → limited p P →
    size p (level s) < tolerance s → ∀ m,
    error s g (plus p (increment s g p n T t1)) (n+1) ≤ C*T^(2*45)*(error s g p n)^2 + K m/T^m := by
  obtain ⟨D,dn,low⟩ := low_jets s 10
  choose Z zn high using fun m => high_jets s A an 10 m
  let B := residualCost s A 9
  let M := bound s 10
  let J := NewtonMetricError.productCost 9
  let C := J*(3*M+D*B)*D^2
  let K := fun m => 3*J*M^2*Z m
  have bn : 0 ≤ B := residualCost_nn s an _
  have mn : 0 ≤ M := bound_nn ..
  have jn : 0 ≤ J := NewtonMetricError.productCost_nonneg _
  have cn : 0 ≤ C := by dsimp only [C]; positivity
  have kn (m : ℕ) : 0 ≤ K m := by have zz := zn m; dsimp [K]; positivity
  refine ⟨C,K,cn,kn,?_⟩
  intro g gb p n P T p1 t1 pt scales width bp good m
  let e := error s g p n
  let v := increment s g p n T t1
  let z := discarded s g p n T t1
  let U := window s (n+1)
  let q := D*T^27*e
  let h := Z m/T^m
  have en : 0 ≤ e := error_nn ..
  have tp := zero_lt_one.trans_le t1
  have pp := zero_lt_one.trans_le p1
  have qn : 0 ≤ q := by dsimp [q]; positivity
  have hn : 0 ≤ h := div_nonneg (zn _) (pow_nonneg tp.le _)
  have uo : IsOpen U := isOpen_ball
  have sub : U ⊆ ball 0 s.R := (in_source s (n+1)).trans (ball_subset_ball s.balls.2.2)
  have l := low g A an gb p n P T p1 t1 pt width bp good
  have t := high m g gb p n P T p1 t1 scales width bp good
  have gbg := backgrounds s p p1 bp good 10
  have ten : 10 ≤ level s := by unfold level; omega
  have sf : ContDiffOn ℝ ∞ (background s p) U := (s.sf.add (field_smooth p).contDiffOn).mono sub
  have sa : ContDiffOn ℝ ∞ (weight s p) U := (s.sa.add (factor_smooth p).contDiffOn).mono sub
  have vb : JetsOn U (field v) 10 q := fun k hk x _ => l.1 k hk x (mem_univ x)
  have zb : JetsOn U (field z) 10 h := fun k hk x _ => t.1 k hk x (mem_univ x)
  have a : Bound U (weight s p) 9 1 M :=
    ⟨sa,from_plain le_rfl mn (plain gbg.2 sub ((by decide : 9 ≤ 10).trans ten) (by decide))⟩
  have b : Bound U (factor v) 9 1 q :=
    ⟨(factor_smooth v).contDiffOn,from_plain le_rfl qn (fun k hk x _ => l.2 k (by omega) x (mem_univ _))⟩
  have c : Bound U (factor z) 9 1 h :=
    ⟨(factor_smooth z).contDiffOn,from_plain le_rfl hn (fun k hk x _ => t.2 k (by omega) x (mem_univ _))⟩
  have fg : background s (plus p v) = background s p+field v := by simp [background,field_plus,add_assoc]
  have ag : weight s (plus p v) = weight s p+factor v := by simp [weight,factor_plus,add_assoc]
  have post (i j : Fin 4) : JetsOn U (residual s g (plus p v) i j) 9 (3*J*M^2*h+J*(3*M+q)*q^2) := by
    have geom := NewtonMetricError.after_step uo le_rfl mn qn hn sf (field_smooth v).contDiffOn
      (field_smooth z).contDiffOn a b c (direction_of_plain uo sf mn (plain gbg.1 sub ten le_rfl))
      (direction_of_plain uo (field_smooth v).contDiffOn qn vb) (direction_of_plain uo (field_smooth z).contDiffOn hn zb)
      i j (fun x hx => exact_split s g p n p1 t1 bp good x hx i j)
    intro k hk x hx
    unfold NewtonState.residual
    rw [fg,ag]
    simpa only [one_pow,mul_one] using geom k hk x hx
  have errCap : e ≤ B*T^9 := by
    apply (error_le (mul_nonneg bn (pow_nonneg pp.le 9)) (fun i j k hk x hx => ?_)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pp.le pt 9) bn)
    exact ScaledJets.plain (residual_bound s g an gb p p1 bp good 9 i j) p1 bn k hk x (in_source s n hx)
  have enlarge : q ≤ D*B*T^36 := (mul_le_mul_of_nonneg_left errCap (mul_nonneg dn (pow_nonneg tp.le 27))).trans_eq
    (by ring)
  have guard : 3*M+q ≤ (3*M+D*B)*T^36 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ t1)) enlarge
  have nonneg : 0 ≤ 3*J*M^2*h+J*(3*M+q)*q^2 := by positivity
  apply (error_le nonneg post).trans
  calc
    _ ≤ 3*J*M^2*h+J*((3*M+D*B)*T^36)*q^2 := add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left guard jn) (sq_nonneg _)) _
    _ = _ := by dsimp only [C,K,h,q,e]; ring

end
end Conformal49.NewtonRecurrence
