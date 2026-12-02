import Schlafli.SeeleyCube
import Schlafli.SeeleyParameters

namespace Schlafli.SeeleyCube
open SeeleyParameters SeeleyInterval Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def clamp (x : P) : P := fun i => max 0 (min 1 (x i))

theorem clamp_mem (x : P) : clamp x ∈ unitCube := by
  intro i; exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq {x : P} (hx : x ∈ unitCube) : clamp x = x := by
  funext i; simp [clamp,min_eq_right (hx i).2,max_eq_right (hx i).1]

theorem continuous_clamp : Continuous clamp := by
  exact continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

theorem continuous_cube_bounded (g : P → E) (hg : Continuous g) {A : ℝ} (hA : ∀ x, ‖g x‖ ≤ A) :
    Continuous (cube g) := by
  have inner {Y : Type} [TopologicalSpace Y] (a b t : Y → ℝ)
      (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
      Continuous (fun y => interval (fun c => g ![a y,b y,c]) (t y)) := by
    apply continuousInterval _ t _ ht (fun y c => hA _)
    apply hg.comp
    apply continuous_pi; intro i; fin_cases i
    · exact ha.comp continuous_fst
    · exact hb.comp continuous_fst
    · exact continuous_snd
  have middle {Y : Type} [TopologicalSpace Y] (a b t : Y → ℝ)
      (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
      Continuous (fun y => interval (fun b' => interval (fun c => g ![a y,b',c]) (t y)) (b y)) := by
    apply continuousInterval _ b _ hb (fun y b' => boundedInterval _ A (fun _ => hA _) _)
    exact inner _ _ _ (ha.comp continuous_fst) continuous_snd (ht.comp continuous_fst)
  apply continuousInterval _ (fun x : P => x 0) _ (continuous_apply 0)
    (fun x a => boundedInterval _ (upper A) (fun b => boundedInterval _ A (fun _ => hA _) _) _)
  exact middle _ _ _ continuous_snd ((continuous_apply 1).comp continuous_fst)
    ((continuous_apply 2).comp continuous_fst)

theorem continuous_cube (f : P → E) (hf : Continuous f) : Continuous (cube f) := by
  let g := f ∘ clamp
  have c : Continuous g := hf.comp continuous_clamp
  have bc := (isCompact_Icc (a:=(0:P)) (b:=(fun _ => (1:ℝ)))).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨A,b⟩ := bc
  have bd (x : P) : ‖g x‖ ≤ A := b (clamp x) ⟨fun i => (clamp_mem x i).1,fun i => (clamp_mem x i).2⟩
  have eq : cube f=cube g := cube_dependsOnly (fun x hx => by simp [g,clamp_eq hx])
  rw [eq]; exact continuous_cube_bounded g c bd

#print axioms continuous_cube
end
end Schlafli.SeeleyCube
