import Conformal49.ReferenceFourTraces

/-! Recover the entire conformal metric from the actual ten-equation
solution, with all identities holding on one open cylinder. -/
namespace Conformal49.ReferenceFourInduced
noncomputable section
open Set Filter LongGram
open AnalyticMetricConstraints (Domain timeAxis spaceAxis)
open CKFirstOrder (Fields tangentialMetric axis)
open CKNormalForm (I A spatial time)
open LongThreeCartesian (X e)
open LongSurfaceCK (linear_dir dirA)
open LongSurfaceRealization (append append_dot)
open ReferenceFourEvolution (Data gamma mix tt)
open ReferenceFourRows (one two scaled christ entries Eqn)
open ReferenceFourTraces (Trace position inPlane speed)
open ReferenceSliceMatrix (head fields)
open Schlafli.FourDimAnalyticSlice (Nine)
open Schlafli.DirectionalJetWords (dir dir_congr)
open scoped ContDiff Topology RealInnerProductSpace
set_option maxRecDepth 6500

theorem analytic_position {u : Fields} {p : Domain} (a : ∀ k, AnalyticAt ℝ (u k) p) :
    AnalyticAt ℝ (position u) p := analyticAt_pi_iff.mpr fun k => a k.castSucc

private def coord (k : Fin 9) : Vec 9 →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 9 => ℝ) k

theorem deriv_position {u : Fields} {z : Domain} (a : ∀ k, AnalyticAt ℝ (u k) z) (i : I) :
    dir (axis i) (position u) z = one u i z := by
  funext k
  exact (linear_dir (coord k) (analytic_position a).differentiableAt (axis i)).symm

theorem hessian_position {u : Fields} {Ω : Set Domain} (op : IsOpen Ω)
    (an : ∀ k, AnalyticOnNhd ℝ (u k) Ω) {z : Domain} (hz : z∈Ω) (i j : I) :
    dir (axis i) (dir (axis j) (position u)) z = two u i j z := by
  have eq : EqOn (dir (axis j) (position u)) (one u j) Ω :=
    fun p hp => deriv_position (fun k => an k p hp) j
  rw [dir_congr op eq (axis i) hz]
  have ha : AnalyticAt ℝ (one u j) z := analyticAt_pi_iff.mpr fun k => dirA (an k.castSucc z hz) (axis j)
  funext k
  exact (linear_dir (coord k) ha.differentiableAt (axis i)).symm

private theorem slice_christ {Ω : Set Domain} (op : IsOpen Ω) {u : Fields} {g : CKFirstOrder.Metric}
    (sym : ∀ i j, g i j = g j i) (ua : ∀ k, AnalyticOnNhd ℝ (u k) Ω)
    (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) Ω) {x : X} (hx : (x,(0:ℝ))∈Ω)
    (u₀ : u 9 (x,0) = 0) (spa : ∀ a, dir (spaceAxis a) (u 9) (x,0) = 0) (i j : A) :
    christ g u i j (x,0) = gamma g i j x - tangentialMetric g i j x * dir timeAxis (u 9) (x,0) := by
  let p : Domain := (x,0)
  have d (a : Domain) (b c : I) := ScaledMetricJets.first op (ua 9).contDiffOn_of_completeSpace
    (ga b c).contDiffOn_of_completeSpace a hx
  change (dir (spaceAxis i) (scaled g u time (spatial j)) p +
    dir (spaceAxis j) (scaled g u time (spatial i)) p - dir timeAxis (scaled g u (spatial i) (spatial j)) p)/2 = _
  simp only [scaled,d,p,ScaledMetricJets.scale,u₀,spa,mul_zero,zero_mul,Real.exp_zero,one_mul,add_zero]
  rw [sym time (spatial j),sym time (spatial i)]
  unfold gamma ReferenceFourEvolution.trace tangentialMetric
  change _ = (_+_-_)/2 - g (spatial i) (spatial j) (x,0) * dir timeAxis (u 9) (x,0)
  simp only [spatial,show time=Fin.last 3 from rfl]
  ring

def Induced (g : CKFirstOrder.Metric) (u : Fields) (z : Domain) : Prop :=
  ∀ i j, one u i z ⬝ᵥ one u j z = scaled g u i j z

theorem on_cylinder {g : CKFirstOrder.Metric} {u : Fields} {F : X → Vec 8} {v : X → Nine} {r V}
    (sym : ∀ i j, g i j = g j i) (D : Data g F v r V) {S : Set X} {T : Set ℝ}
    (hs : IsOpen S) (ht : IsOpen T) (hc : IsPreconnected T) (tz : 0∈T) (sub : S⊆V)
    (ua : ∀ k, AnalyticOnNhd ℝ (u k) (S ×ˢ T)) (ga : ∀ i j, AnalyticOnNhd ℝ (g i j) (S ×ˢ T))
    (tr : Trace u F v r S) (eqs : ∀ p∈S ×ˢ T, Eqn g u p) :
    ∀ p∈S ×ˢ T, Induced g u p := by
  let Ω := S ×ˢ T
  let L := (EuclideanSpace.equiv (Fin 9) ℝ).symm.toContinuousLinearMap
  let G := fun p => L (position u p)
  have op : IsOpen Ω := hs.prod ht
  have pa (z) (hz : z∈Ω) := analytic_position (fun k => ua k z hz)
  have ag : ContDiffOn ℝ ∞ G Ω := fun p hp => ((L.analyticAt _).comp (pa p hp)).contDiffAt.contDiffWithinAt
  have ds (i) (z) (hz : z∈Ω) : dir (axis i) G z = L (one u i z) :=
    (linear_dir L (pa z hz).differentiableAt _).trans (congrArg L (deriv_position (fun k => ua k z hz) i))
  have dd (i j) (z) (hz : z∈Ω) : dir (axis i) (dir (axis j) G) z = L (two u i j z) := by
    have all (p) (hp : p∈Ω) : dir (axis j) G p = L (dir (axis j) (position u) p) :=
      linear_dir L (pa p hp).differentiableAt _
    exact (dir_congr op all _ hz).trans ((linear_dir L (dirA (pa z hz) _).differentiableAt _).trans
      (congrArg L (hessian_position op ua hz i j)))
  have dot (a b : Vec 9) : ⟪L a,L b⟫ = a ⬝ᵥ b := LongSurfaceEvolution.inner_dot a b
  have sm (i j : I) : ContDiffOn ℝ ∞ (scaled g u i j) Ω :=
    fun z hz => (ReferenceFourRows.scaledA _ _ (ua 9 z hz) (ga i j z hz)).contDiffAt.contDiffWithinAt
  have init (x) (hx : x∈S) := ReferenceFourTraces.values hs (fun y hy => D.1.2.2.1 y (sub hy))
    (fun k y hy => ua k (y,0) ⟨hy,tz⟩) tr hx
  have plain (x) (hx : x∈S) (i j : I) : scaled g u i j (x,0) = g i j (x,0) := by
    simp [scaled,ScaledMetricJets.scaled,ScaledMetricJets.scale,(init x hx).2.1]
  have hds (a : A) := ReferenceFourRows.axes_sp a
  have hdt := ReferenceFourRows.axes_t
  have res := AnalyticMetricConstraints.induced_metric hs ht hc tz G (entries g u) ag (sm _ _) (fun i => sm _ _) (fun i j => sm _ _)
    (by
      intro x hx
      change ⟪dir timeAxis G (x,0),dir timeAxis G (x,0)⟫ - scaled g u time time (x,0) = 0
      rw [← hdt,ds _ _ ⟨hx,tz⟩,dot,(init x hx).2.2.1,plain _ hx]
      apply sub_eq_zero.mpr
      have len := (D.2.2.2.2 x (sub hx)).2.2.2
      change append 8 (head (v x),r x) ⬝ᵥ append 8 (head (v x),r x) = _
      rw [append_dot]
      simpa only [head,dotProduct,pow_two,tt,ReferenceFourEvolution.trace] using len)
    (by
      intro i x hx
      change ⟪dir timeAxis G (x,0),dir (spaceAxis i) G (x,0)⟫ - scaled g u time (spatial i) (x,0) = 0
      rw [← hdt,← hds i,ds _ _ ⟨hx,tz⟩,ds _ _ ⟨hx,tz⟩,dot,(init x hx).2.2.1,(init x hx).2.2.2.2.1,plain _ hx]
      apply sub_eq_zero.mpr
      change append 8 (head (v x),r x) ⬝ᵥ append 8 (dir (e i) F x,0) = _
      rw [append_dot,mul_zero,add_zero,dotProduct_comm]
      exact (ReferenceFourSliceRows.slice_eqs sym D (sub hx)).1 i)
    (by
      intro i j x hx
      change ⟪dir (spaceAxis i) G (x,0),dir (spaceAxis j) G (x,0)⟫ - scaled g u (spatial i) (spatial j) (x,0) = 0
      rw [← hds i,← hds j,ds _ _ ⟨hx,tz⟩,ds _ _ ⟨hx,tz⟩,dot,(init x hx).2.2.2.2.1,(init x hx).2.2.2.2.1,plain _ hx]
      apply sub_eq_zero.mpr
      change append 8 (dir (e i) F x,0) ⬝ᵥ append 8 (dir (e j) F x,0) = _
      rw [append_dot,zero_mul,add_zero]
      exact D.1.2.2.2.2.1 x (sub hx) i j)
    (by
      intro i j x hx
      change ⟪dir (spaceAxis i) (dir (spaceAxis j) G) (x,0),dir timeAxis G (x,0)⟫ - christ g u i j (x,0) = 0
      rw [← hds i,← hds j,← hdt,dd _ _ _ ⟨hx,tz⟩,ds _ _ ⟨hx,tz⟩,dot,(init x hx).2.2.2.2.2.1,(init x hx).2.2.1]
      rw [slice_christ op sym ua ga ⟨hx,tz⟩ (init x hx).2.1 (init x hx).2.2.2.2.2.2,(init x hx).2.2.2.1]
      change append 8 (dir (e i) (dir (e j) F) x,0) ⬝ᵥ append 8 (head (v x),r x) - _ = 0
      rw [append_dot,zero_mul,add_zero]
      linarith only [(ReferenceFourSliceRows.slice_eqs sym D (sub hx)).2 i j])
    (by
      intro p hp
      change ⟪dir timeAxis (dir timeAxis G) p,dir timeAxis G p⟫ = dir timeAxis (scaled g u time time) p / 2
      rw [← hdt,dd _ _ _ hp,ds _ _ hp,dot,dotProduct_comm]
      have eq := ReferenceFourRows.first_pairing op ua ga hp (eqs p hp) time
      rw [hdt] at eq ⊢
      linarith only [eq])
    (by
      intro i p hp
      change ⟪dir timeAxis (dir timeAxis G) p,dir (spaceAxis i) G p⟫ =
        dir timeAxis (scaled g u time (spatial i)) p - dir (spaceAxis i) (scaled g u time time) p / 2
      rw [← hdt,← hds i,dd _ _ _ hp,ds _ _ hp,dot,dotProduct_comm]
      rw [hdt]
      exact ReferenceFourRows.first_pairing op ua ga hp (eqs p hp) (spatial i))
    (by
      intro i j p hp
      change ⟪dir timeAxis (dir timeAxis G) p,dir (spaceAxis i) (dir (spaceAxis j) G) p⟫ =
        ⟪dir (spaceAxis i) (dir timeAxis G) p,dir (spaceAxis j) (dir timeAxis G) p⟫ +
        dir timeAxis (christ g u i j) p - dir (spaceAxis i) (dir (spaceAxis j) (scaled g u time time)) p / 2
      rw [← hdt,← hds i,← hds j,dd _ _ _ hp,dd _ _ _ hp,dd _ _ _ hp,dd _ _ _ hp,dot,dot,dotProduct_comm (two u time time p)]
      simpa only [ReferenceFourRows.secondValue,hdt,hds] using ReferenceFourRows.second_pairing op sym ua ga hp (eqs p hp) i j)
  intro p hp i j
  obtain ⟨r₀,m,t⟩ := res p hp
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      change ⟪dir timeAxis G p,dir timeAxis G p⟫ = scaled g u time time p at r₀
      rwa [← hdt,ds _ _ hp,dot] at r₀
    | cast j =>
      have h : ⟪dir timeAxis G p,dir (spaceAxis j) G p⟫ = scaled g u time (spatial j) p := m j
      rwa [← hdt,← hds j,ds _ _ hp,ds _ _ hp,dot] at h
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      have h : ⟪dir timeAxis G p,dir (spaceAxis i) G p⟫ = scaled g u time (spatial i) p := m i
      rw [← hdt,← hds i,ds _ _ hp,ds _ _ hp,dot,dotProduct_comm] at h
      change _ = scaled g u (spatial i) time p
      simpa only [scaled,sym (spatial i) time] using h
    | cast j =>
      have h : ⟪dir (spaceAxis i) G p,dir (spaceAxis j) G p⟫ = scaled g u (spatial i) (spatial j) p := t i j
      rwa [← hds i,← hds j,ds _ _ hp,ds _ _ hp,dot] at h

end
end Conformal49.ReferenceFourInduced
