import Conformal49.ReferenceFourOriginal
import Conformal49.ReferenceFourGerm
import Conformal49.CKExistence

namespace Conformal49.ReferenceFourOriginal
open LongGram
/-- One analytic local embedding with the Euclidean conformal metric and
all ten specified central Hessians. Each hypothesis is a classical
zero-data analytic existence principle in the appropriate finite dimension. -/
theorem reference
    (ck₁ : CKProlongation.ZeroDataCK 1 (CKProlongation.Aug 1 (LongSurfaceCK.State (Vec 7))))
    (ck₂ : CKProlongation.ZeroDataCK 2 (CKProlongation.Aug 2 (LongThreeCK.State (Vec 8))))
    (ck₃ : CKProlongation.ZeroDataCK 3 (CKProlongation.Aug 3 CKFirstOrder.State)) :
    ∃ W F a, Reference W F a := by
  obtain ⟨O,G,u,M⟩ := ReferenceFourGerm.germ ck₁ ck₂ ck₃
  exact undo M

/-- The analytic reference embedding and all ten prescribed central Hessians. -/
theorem reference_unconditional : ∃ W F a, Reference W F a :=
  reference (CKSeries.zeroData 1 _) (CKSeries.zeroData 2 _) (CKSeries.zeroData 3 _)
end Conformal49.ReferenceFourOriginal
