import Conformal49.ReferenceFourEvolution
import Conformal49.ScaledMetricJets

/-! The ten rows of the analytic solution, read as the first and second
geometric evolution equations for the metric exp(2u)g. -/
namespace Conformal49.ReferenceFourRows
noncomputable section
open Set LongGram CKFirstOrder
open CKNormalForm (I A Y spatial time rows rhs h h1 h2 secondRhs)
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open Schlafli.DirectionalJetWords (dir swap)
open Schlafli.FourDimSeed (slots)
open scoped ContDiff Topology
set_option maxRecDepth 6000

def J (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) :=
  jet g (args u (fun a => derivative (spaceAxis a) u) (derivative timeAxis u) z)
def one (u : Fields) (i : I) (z : Domain) : Vec 9 := fun k => dir (axis i) (u k.castSucc) z
def two (u : Fields) (i j : I) (z : Domain) : Vec 9 := fun k => dir (axis i) (dir (axis j) (u k.castSucc)) z
def acceleration (u : Fields) (z : Domain) : Components := fun k => dir timeAxis (dir timeAxis (u k)) z
def Eqn (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) :=
  (rows (J g u z)).mulVec (acceleration u z) = rhs (J g u z)
def scaled (g : CKFirstOrder.Metric) (u : Fields) (i j : I) := ScaledMetricJets.scaled (u 9) (g i j)
def entries (g : CKFirstOrder.Metric) (u : Fields) : AnalyticMetricConstraints.Entries :=
  ⟨scaled g u time time,fun a => scaled g u time (spatial a),fun a b => scaled g u (spatial a) (spatial b)⟩
def christ (g : CKFirstOrder.Metric) (u : Fields) (a b : A) := (entries g u).christoffel a b
def secondValue (g : CKFirstOrder.Metric) (u : Fields) (a b : A) (z : Domain) :=
  two u (spatial a) time z ⬝ᵥ two u (spatial b) time z +
    dir timeAxis (christ g u a b) z - dir (spaceAxis a) (dir (spaceAxis b) (scaled g u time time)) z / 2

@[simp] theorem axes_sp (i : A) : axis (spatial i) = spaceAxis i := by simp only [axis,spatial,Fin.lastCases_castSucc]
@[simp] theorem axes_t : axis time = timeAxis := by rw [show time = Fin.last 3 from rfl]; simp only [axis,Fin.lastCases_last]

private theorem firstRow (j : CKNormalForm.Jet ℝ) (v : Components) (p : (rows j).mulVec v = rhs j) (i : I) :
    j.dF i ⬝ᵥ (fun k : Y => v k.castSucc) = h1 j time i time - h1 j time time i / 2 := by
  have eq := congrFun p (i.castAdd 6)
  change ∑ k, rows j (i.castAdd 6) k * v k = _ at eq
  rw [Fin.sum_univ_castSucc] at eq
  have hr : (i.castAdd 6).val < 4 := i.isLt
  have l (k : Y) : k.castSucc.val < 9 := k.isLt
  have nl : ¬(Fin.last 9).val < 9 := by decide
  simpa only [rows,rhs,dif_pos hr,dif_neg nl,dif_pos (l _),zero_mul,add_zero] using eq

private theorem secondRow (j : CKNormalForm.Jet ℝ) (v : Components) (p : (rows j).mulVec v = rhs j) (s : Fin 6) :
    j.ddF (slots s).1 (spatial (slots s).2) ⬝ᵥ (fun k : Y => v k.castSucc) =
      secondRhs j (slots s).1 (slots s).2 (v (Fin.last 9)) := by
  have eq := congrFun p (Fin.natAdd 4 s)
  change ∑ k, rows j (Fin.natAdd 4 s) k * v k = _ at eq
  rw [Fin.sum_univ_castSucc] at eq
  have hr : ¬(Fin.natAdd 4 s).val < 4 := by change ¬4+s.val < 4; omega
  have idx (h : (Fin.natAdd 4 s).val-4 < 6) : (⟨(Fin.natAdd 4 s).val-4,h⟩ : Fin 6) = s := by
    apply Fin.ext; change 4+s.val-4=s.val; omega
  have l (k : Y) : k.castSucc.val < 9 := k.isLt
  have nl : ¬(Fin.last 9).val < 9 := by decide
  simp only [rows,rhs,dif_neg hr,dif_neg nl,dif_pos (l _),idx] at eq
  rw [CKNormalForm.isolate_pure_time]
  exact eq_sub_of_add_eq eq

theorem field₁ (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) (i : I) :
    (J g u z).dF i = one u i z := by
  funext k
  induction i using Fin.lastCases <;> simp only [J,jet,args,packed,ReferenceFourRows.one,CKFirstOrder.slope,axis,Fin.lastCases_last,Fin.lastCases_castSucc,derivative]
theorem field₂ (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) (a : A) (i : I) :
    (J g u z).ddF a i = two u (spatial a) i z := by
  funext k
  induction i using Fin.lastCases <;> simp only [J,jet,args,packedDerivative,packed,ReferenceFourRows.two,CKFirstOrder.slope,spatial,axis,Fin.lastCases_last,Fin.lastCases_castSucc,derivative]
theorem scalar₁ (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) (i : I) :
    (J g u z).du i = dir (axis i) (u 9) z := by
  induction i using Fin.lastCases <;> simp only [J,jet,args,packed,CKFirstOrder.slope,axis,Fin.lastCases_last,Fin.lastCases_castSucc,derivative]
theorem scalar₂ (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) (a : A) (i : I) :
    (J g u z).ddu a i = dir (spaceAxis a) (dir (axis i) (u 9)) z := by
  induction i using Fin.lastCases <;> simp only [J,jet,args,packedDerivative,packed,CKFirstOrder.slope,axis,Fin.lastCases_last,Fin.lastCases_castSucc,derivative]

theorem scaledA {g : CKFirstOrder.Metric} {u : Fields} {z : Domain} (i j : I)
    (ha : AnalyticAt ℝ (u 9) z) (hg : AnalyticAt ℝ (g i j) z) : AnalyticAt ℝ (scaled g u i j) z :=
  (analyticAt_rexp.comp (analyticAt_const.mul ha)).mul hg

private theorem jet₁ {Ω : Set Domain} (op : IsOpen Ω) {g : CKFirstOrder.Metric} {u : Fields}
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    (i j k : I) {z : Domain} (hz : z∈Ω) :
    h1 (J g u z) i j k = dir (axis k) (scaled g u i j) z := by
  rw [h1,scalar₁]
  exact (ScaledMetricJets.first op (ua 9).contDiffOn_of_completeSpace
    (ga i j).contDiffOn_of_completeSpace _ hz).symm

private theorem jet₂ {Ω : Set Domain} (op : IsOpen Ω) {g : CKFirstOrder.Metric} {u : Fields}
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    (i j k l : I) {z : Domain} (hz : z∈Ω) :
    h2 (J g u z) i j k l (dir (axis k) (dir (axis l) (u 9)) z) =
    dir (axis k) (dir (axis l) (scaled g u i j)) z := by
  simp only [h2,scalar₁]
  exact (ScaledMetricJets.second op (ua 9).contDiffOn_of_completeSpace
    (ga i j).contDiffOn_of_completeSpace _ _ hz).symm

theorem first_pairing {Ω : Set Domain} (op : IsOpen Ω) {g : CKFirstOrder.Metric} {u : Fields}
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    {z : Domain} (hz : z∈Ω) (eqn : Eqn g u z) (i : I) :
    one u i z ⬝ᵥ two u time time z =
      dir timeAxis (scaled g u time i) z - dir (axis i) (scaled g u time time) z / 2 := by
  have acc : (fun k : Y => acceleration u z k.castSucc) = two u time time z := by
    funext k; simp only [acceleration,ReferenceFourRows.two,axes_t]
  simpa only [field₁,jet₁ op ua ga _ _ _ hz,acc,axes_t] using firstRow _ _ eqn i

theorem christ_rate {g : CKFirstOrder.Metric} {u : Fields} (a b : A) {z : Domain}
    (ga : ∀ i j, AnalyticAt ℝ (g i j) z) (ua : AnalyticAt ℝ (u 9) z) :
    dir timeAxis (christ g u a b) z =
      (dir timeAxis (dir (spaceAxis a) (scaled g u time (spatial b))) z +
       dir timeAxis (dir (spaceAxis b) (scaled g u time (spatial a))) z -
       dir timeAxis (dir timeAxis (scaled g u (spatial a) (spatial b))) z)/2 := by
  let F := dir (spaceAxis a) (scaled g u time (spatial b))
  let G := dir (spaceAxis b) (scaled g u time (spatial a))
  let H := dir timeAxis (scaled g u (spatial a) (spatial b))
  have fa : AnalyticAt ℝ F z := LongSurfaceCK.dirA (scaledA time (spatial b) ua (ga _ _)) (spaceAxis a)
  have fb : AnalyticAt ℝ G z := LongSurfaceCK.dirA (scaledA time (spatial a) ua (ga _ _)) (spaceAxis b)
  have fc : AnalyticAt ℝ H z := LongSurfaceCK.dirA (scaledA (spatial a) (spatial b) ua (ga _ _)) timeAxis
  change (fderiv ℝ (fun p => (F p+G p-H p)/2) z) timeAxis = _
  have dl := ((fa.differentiableAt.hasFDerivAt.add fb.differentiableAt.hasFDerivAt).sub
    fc.differentiableAt.hasFDerivAt).mul_const (2:ℝ)⁻¹
  simp only [div_eq_mul_inv]
  rw [dl.fderiv]
  simp [F,G,H,dir,mul_comm]

theorem second_pairing {Ω : Set Domain} (op : IsOpen Ω) {g : CKFirstOrder.Metric} {u : Fields}
    (sym : ∀ i j, g i j = g j i)
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω)
    {z : Domain} (hz : z∈Ω) (eqn : Eqn g u z) (a b : A) :
    two u (spatial a) (spatial b) z ⬝ᵥ two u time time z = secondValue g u a b z := by
  have val (i j : A) := christ_rate (g:=g) (u:=u) i j (z:=z) (fun k l => ga k l z hz) (ua 9 z hz)
  have hs (i j : I) : scaled g u i j = scaled g u j i := by unfold scaled; rw [sym i j]
  have mixed (i : A) : (J g u z).ddu i time = dir (axis (spatial i)) (dir (axis time) (u 9)) z := by
    simp only [scalar₂,axes_sp]
  have slot (s : Fin 6) : two u (spatial (slots s).1) (spatial (slots s).2) z ⬝ᵥ two u time time z =
      secondValue g u (slots s).1 (slots s).2 z := by
    let p := (slots s).1
    let q := (slots s).2
    have r := secondRow _ _ eqn s
    change (J g u z).ddF p (spatial q) ⬝ᵥ _ = secondRhs (J g u z) p q (acceleration u z (Fin.last 9)) at r
    have pq : (J g u z).ddu p (spatial q) = dir (axis (spatial p)) (dir (axis (spatial q)) (u 9)) z :=
      by simp only [scalar₂,axes_sp]
    have tt : acceleration u z (Fin.last 9) = dir (axis time) (dir (axis time) (u 9)) z := by rw [axes_t]; rfl
    simp only [secondRhs,field₂,mixed,pq,tt] at r
    rw [jet₂ op ua ga (spatial q) time (spatial p) time hz,
        jet₂ op ua ga (spatial p) time (spatial q) time hz,
        jet₂ op ua ga (spatial p) (spatial q) time time hz,
        jet₂ op ua ga time time (spatial p) (spatial q) hz] at r
    simp only [axes_sp,axes_t] at r
    rw [swap (scaledA _ _ (ua 9 z hz) (ga (spatial q) time z hz)).contDiffAt (spaceAxis p) timeAxis,
      swap (scaledA _ _ (ua 9 z hz) (ga (spatial p) time z hz)).contDiffAt (spaceAxis q) timeAxis] at r
    have acc : (fun k : Fin 9 => acceleration u z k.castSucc) = two u time time z := by
      funext k; simp only [acceleration,ReferenceFourRows.two,axes_t]
    rw [acc] at r
    change two u (spatial p) (spatial q) z ⬝ᵥ two u time time z = secondValue g u p q z
    unfold secondValue
    rw [val,hs time (spatial q),hs time (spatial p)]
    change _ = two u (spatial p) time z ⬝ᵥ two u (spatial q) time z + _ / 2 at r
    linear_combination r
  have symV : secondValue g u b a z = secondValue g u a b z := by
    have cg : christ g u b a = christ g u a b := by
      funext p
      change (_ + _ - dir timeAxis (scaled g u (spatial b) (spatial a)) p)/2 = _
      rw [hs (spatial b) (spatial a),add_comm]
      rfl
    rw [secondValue,secondValue,dotProduct_comm, cg,swap (scaledA _ _ (ua 9 z hz) (ga time time z hz)).contDiffAt]
  have symF : two u (spatial b) (spatial a) z = two u (spatial a) (spatial b) z := by
    funext k
    exact swap (ua k.castSucc z hz).contDiffAt _ _
  have cover : ∀ i j : A, ∃ s, slots s = (i,j) ∨ slots s = (j,i) := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨s,h|h⟩ := cover a b
  · simpa only [h] using slot s
  · have rev := slot s
    rw [h] at rev
    exact symF ▸ symV ▸ rev

end
end Conformal49.ReferenceFourRows
