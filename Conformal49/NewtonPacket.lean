import Conformal49.NewtonChartSmoothing
import Conformal49.MetricRowBounds

/-! One Fourier state records all nine components of the map increment and
the scalar increment. Its single low-frequency norm controls the derivatives
of every finite stage, even when the number of preceding steps grows. -/
namespace Conformal49.NewtonPacket
open Set Filter Metric TorusFourier FrequencyGrid NewtonSpectrum NewtonSynthesis
open PhysicalJetBounds MetricRowBounds Schlafli.FourDimReconstruction
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

structure Packet where
  c : Fin 10 → Mode → ℂ
  rapid : ∀ i, Rapid (c i)

def limited (p : Packet) (P : ℝ) := ∀ i k, P < FrequencyGrid.radius k → p.c i k = 0
def size (p : Packet) (d : ℕ) := ∑ i, grade d (p.c i)
def tuple (p : Packet) (x : E) (i : Fin 10) := synth (p.c i) x
def field (p : Packet) : E → W := velocityMap ∘ tuple p
def factor (p : Packet) (x : E) := tuple p x (Fin.last 9)
def cost (n : ℕ) : ℝ := (1+‖velocityMap‖)*4^n

theorem size_nonneg (p : Packet) (d : ℕ) : 0 ≤ size p d :=
  Finset.sum_nonneg (fun _ _ => NewtonSpectrum.nonneg ..)
theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := by unfold cost; positivity
theorem field_smooth (p : Packet) : ContDiff ℝ ∞ (field p) :=
  velocityMap.contDiff.comp (contDiff_pi.mpr (fun i => NewtonSynthesis.smooth (p.rapid i)))
theorem factor_smooth (p : Packet) : ContDiff ℝ ∞ (factor p) := NewtonSynthesis.smooth (p.rapid _)

def empty : Packet where
  c := fun _ _ => 0
  rapid := fun _ s => by
    change Summable (fun k : Mode => ‖(0:ℂ)‖*FrequencyGrid.radius k^s)
    simpa only [norm_zero,zero_mul] using (summable_zero : Summable (fun _ : Mode => (0:ℝ)))
theorem empty_size (d : ℕ) : size empty d = 0 := by simp [size,empty,grade,mass]
theorem empty_tuple (x : E) : tuple empty x = 0 := by
  funext i
  simp [tuple,empty,synth,term]
theorem empty_field : field empty = 0 := by
  funext x
  change velocityMap (tuple empty x) = 0
  rw [empty_tuple,map_zero]
theorem empty_factor : factor empty = 0 := by ext x; simp [factor,tuple,synth,term,empty]
theorem empty_limited (P : ℝ) : limited empty P := fun _ _ _ => rfl

private theorem mass_add (p q : Packet) (i : Fin 10) (s : ℕ) (k : Mode) :
    mass s (fun k => p.c i k+q.c i k) k ≤ mass s (p.c i) k+mass s (q.c i) k := by
  unfold mass
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le ..) (pow_nonneg (radius_pos _).le _)

def plus (p q : Packet) : Packet where
  c := fun i k => p.c i k + q.c i k
  rapid := fun i s => ((p.rapid i s).add (q.rapid i s)).of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg (radius_pos k).le _)) (mass_add p q i s)

theorem plus_size (p q : Packet) (d : ℕ) : size (plus p q) d ≤ size p d+size q d := by
  unfold size
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact (((plus p q).rapid i d).tsum_le_tsum (mass_add p q i d) ((p.rapid i d).add (q.rapid i d))).trans_eq
    ((p.rapid i d).tsum_add (q.rapid i d))

theorem plus_limited {p q : Packet} {P Q : ℝ} (a : limited p P) (b : limited q Q) (pq : P ≤ Q) :
    limited (plus p q) Q := by
  intro i k high
  simp only [plus,a i k (pq.trans_lt high),b i k high,add_zero]

private theorem terms (p : Packet) (i : Fin 10) (x : E) : Summable (fun k => term (p.c i) k x) := by
  apply Summable.of_norm_bounded _ (p.rapid i 0)
  intro k
  simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul] using term_jets (p.c i) 0 k x

theorem tuple_plus (p q : Packet) (x : E) : tuple (plus p q) x = tuple p x+tuple q x := by
  funext i
  change (∑' k, term (fun k => p.c i k+q.c i k) k x) = _+_
  rw [show tuple p x i = ∑' k, term (p.c i) k x from rfl,
    show tuple q x i = ∑' k, term (q.c i) k x from rfl,←(terms p i x).tsum_add (terms q i x)]
  apply tsum_congr
  intro k
  simp only [term,add_mul,Complex.add_re]

theorem field_plus (p q : Packet) : field (plus p q) = field p+field q := by
  funext x
  change velocityMap (tuple (plus p q) x) = _
  rw [tuple_plus,map_add]
  rfl

theorem factor_plus (p q : Packet) : factor (plus p q) = factor p+factor q := by
  funext x
  exact congrFun (tuple_plus p q x) (Fin.last 9)

theorem jets (p : Packet) {P : ℝ} (one : 1 ≤ P) (band : limited p P) (d n : ℕ) :
    GuardedJets.On univ (field p) d n P (cost n*size p d) ∧
    GuardedJets.On univ (factor p) d n P (cost n*size p d) := by
  have eqk (i) : keep P (p.c i) = p.c i := by
    funext k
    by_cases h : FrequencyGrid.radius k ≤ P
    · simp [keep,h]
    · simp [keep,h,band i k (lt_of_not_ge h)]
  have cd (i : Fin 10) : grade d (p.c i) ≤ size p d := Finset.single_le_sum
    (fun j _ => NewtonSpectrum.nonneg d (p.c j)) (Finset.mem_univ i)
  have sg (i : Fin 10) := NewtonSynthesis.smooth (p.rapid i)
  have est (j s : ℕ) (js : j ≤ s) (sn : s ≤ n) (i : Fin 10) (x : E) :
      ‖iteratedFDeriv ℝ j (synth (p.c i)) x‖ ≤ 4^n*size p d*P^(s-d) := by
    have reg : Summable (mass d (keep P (p.c i))) := by rw [eqk]; exact p.rapid i d
    have g := (NewtonSpectrum.guard one (p.c i) j d reg).2
    rw [eqk] at g
    have cap := mul_le_mul (pow_le_pow_right₀ one (Nat.sub_le_sub_right js d)) (cd i)
      (NewtonSpectrum.nonneg ..) (pow_nonneg (zero_le_one.trans one) _)
    exact (NewtonSynthesis.jets (p.rapid i) j x).trans
      ((mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (js.trans sn)) (g.trans cap)
        (NewtonSpectrum.nonneg ..) (by positivity)).trans_eq (by ring))
  have ss := size_nonneg p d
  have opn := velocityMap.opNorm_nonneg
  have base (k : ℕ) (kn : k ≤ n) : JetsOn univ (tuple p) k (4^n*size p d*P^(k-d)) :=
    FiniteJetTuples.tuple isOpen_univ (fun i => synth (p.c i)) (fun i => (sg i).contDiffOn) k
      (by have z := zero_le_one.trans one; positivity) (fun i j jk x _ => est j k jk kn i x)
  have sm : ContDiff ℝ ∞ (tuple p) := contDiff_pi.mpr sg
  have qn := zero_le_one.trans one
  constructor
  · intro k kn x _
    change ‖iteratedFDeriv ℝ k (velocityMap ∘ tuple p) x‖ ≤ _
    rw [velocityMap.iteratedFDeriv_comp_left sm.contDiffAt (WithTop.coe_le_coe.mpr le_top)]
    apply (velocityMap.norm_compContinuousMultilinearMap_le _).trans
    apply (mul_le_mul_of_nonneg_left (base k kn k le_rfl x (mem_univ _)) opn).trans
    dsimp [cost]; nlinarith only [show 0 ≤ 4^n*size p d*P^(k-d) by positivity]
  · intro k kn x _
    apply (est k k le_rfl kn (Fin.last 9) x).trans
    dsimp [cost]; nlinarith only [show 0 ≤ ‖velocityMap‖*(4^n*size p d*P^(k-d)) by positivity]

end
end Conformal49.NewtonPacket
