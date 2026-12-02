import Conformal49.NewtonRawEstimates

/-! The retained correction is controlled by the current residual at every
order. The discarded correction is smaller than any assigned inverse power
of the new frequency because the preceding frequency has only two thirds
of its logarithmic size. -/
namespace Conformal49.NewtonStepBounds
open Set Filter Metric PhysicalJetBounds NewtonFrame NewtonState NewtonPacket
open NewtonRawEstimates Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 850000

theorem size_bound (s : Frame) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Target s) (A : ℕ → ℝ), (∀ j, 0 ≤ A j) → dataBounds s g A →
    ∀ (p : Packet) (n : ℕ) (P T : ℝ) (p1 : 1 ≤ P) (t1 : 1 ≤ T), P ≤ T →
    (NewtonLocalForcing.width s.c n)⁻¹ ≤ P → limited p P → size p (level s) < tolerance s →
    ∀ j, size (increment s g p n T t1) j ≤ C*T^(j+17)*error s g p n := by
  obtain ⟨D,dn,est⟩ := weak s
  refine ⟨NewtonRawFilter.lowCost*D,mul_nonneg NewtonRawFilter.lowCost_nonneg dn,?_⟩
  intro g A an gb p n P T p1 t1 pt width bp valid j
  have ⟨f,a⟩ := est g A an gb p n P p1 width bp valid
  have pn := zero_le_one.trans p1
  have tn := zero_le_one.trans t1
  have en := error_nn s g p n
  have z := NewtonRawFilter.low_size s.chart (raw s g p n) t1 (show 0 ≤ D*P^9*error s g p n by positivity) f a j
  apply z.trans
  have v : D*P^9*error s g p n ≤ D*T^9*error s g p n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn pt 9) dn) en
  calc
    _ ≤ NewtonRawFilter.lowCost*(D*T^9*error s g p n)*T^(j+8) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v NewtonRawFilter.lowCost_nonneg) (pow_nonneg tn _)
    _ = _ := by rw [pow_add,pow_add]; ring

theorem low_jets (s : Frame) (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : Target s) (A : ℕ → ℝ), (∀ i, 0 ≤ A i) → dataBounds s g A →
    ∀ (p : Packet) (n : ℕ) (P T : ℝ) (p1 : 1 ≤ P) (t1 : 1 ≤ T), P ≤ T →
    (NewtonLocalForcing.width s.c n)⁻¹ ≤ P → limited p P → size p (level s) < tolerance s →
      let v := increment s g p n T t1
      JetsOn univ (field v) j (C*T^(j+17)*error s g p n) ∧
      JetsOn univ (factor v) j (C*T^(j+17)*error s g p n) := by
  obtain ⟨D,dn,est⟩ := size_bound s
  refine ⟨cost j*D,mul_nonneg (cost_nonneg _) dn,?_⟩
  intro g A an gb p n P T p1 t1 pt width bp good
  let v := increment s g p n T t1
  have sz := est g A an gb p n P T p1 t1 pt width bp good j
  have b := NewtonPacket.jets v t1 (NewtonRawFilter.limited_low s.chart _ t1) j j
  have c : cost j*size v j ≤ cost j*D*T^(j+17)*error s g p n :=
    (mul_le_mul_of_nonneg_left sz (cost_nonneg j)).trans_eq (by ring)
  constructor
  · intro k hk x hx
    exact (plain b.1 (Subset.rfl) le_rfl le_rfl k hk x hx).trans c
  · intro k hk x hx
    exact (plain b.2 (Subset.rfl) le_rfl le_rfl k hk x hx).trans c

theorem high_jets (s : Frame) (A : ℕ → ℝ) (an : ∀ i, 0 ≤ A i) (j m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Target s), dataBounds s g A →
    ∀ (p : Packet) (n : ℕ) (P T : ℝ) (p1 : 1 ≤ P) (t1 : 1 ≤ T), P^3 ≤ T^2 →
    (NewtonLocalForcing.width s.c n)⁻¹ ≤ P → limited p P → size p (level s) < tolerance s →
      let z := discarded s g p n T t1
      JetsOn univ (field z) j (C/T^m) ∧ JetsOn univ (factor z) j (C/T^m) := by
  let h := 2*(j+17)+3*m
  let l := j+17+m
  obtain ⟨B,bn,rawHigh⟩ := strong s A an (j+h+8)
  obtain ⟨D,dn,tail⟩ := NewtonRawFilter.tail s.chart j h
  refine ⟨D*B,mul_nonneg dn bn,?_⟩
  intro g gb p n P T p1 t1 scale width bp good
  have est := rawHigh g gb p n P p1 width bp good
  have pp := zero_lt_one.trans_le p1
  have tp := zero_lt_one.trans_le t1
  have eh := tail (raw s g p n) t1 (show 0 ≤ B*P^(j+h+8+9) by positivity) est.1 est.2
  have pq : P^(j+h+8+9) ≤ T^(2*l) := by
    rw [show j+h+8+9=3*l by dsimp [h,l]; omega,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg pp.le _) scale l
  have bal : D*(B*P^(j+h+8+9))/T^h ≤ D*B/T^m := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pq bn) dn)
      (pow_nonneg tp.le h)).trans_eq
    rw [show h=2*l+m by dsimp [h,l]; omega,pow_add]
    field_simp; ring
  exact ⟨fun k hk x hx => (eh.1 k hk x hx).trans bal,fun k hk x hx => (eh.2 k hk x hx).trans bal⟩

end
end Conformal49.NewtonStepBounds
