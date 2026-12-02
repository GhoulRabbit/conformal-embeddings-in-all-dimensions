import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem chunk_3_0 : ((p.drop 0).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_2 : ((p.drop 2).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_4 : ((p.drop 4).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_6 : ((p.drop 6).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_8 : ((p.drop 8).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_10 : ((p.drop 10).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_12 : ((p.drop 12).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_14 : ((p.drop 14).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_16 : ((p.drop 16).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_18 : ((p.drop 18).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_20 : ((p.drop 20).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_22 : ((p.drop 22).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_24 : ((p.drop 24).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_26 : ((p.drop 26).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_28 : ((p.drop 28).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_30 : ((p.drop 30).take 2).all (rowCheck 3) = true := rfl
private theorem chunk_3_32 : ((p.drop 32).take 2).all (rowCheck 3) = true := rfl
theorem all_3 : p.all (rowCheck 3) = true := by
  have h : p = ((p.drop 0).take 2) ++ ((p.drop 2).take 2) ++ ((p.drop 4).take 2) ++ ((p.drop 6).take 2) ++ ((p.drop 8).take 2) ++ ((p.drop 10).take 2) ++ ((p.drop 12).take 2) ++ ((p.drop 14).take 2) ++ ((p.drop 16).take 2) ++ ((p.drop 18).take 2) ++ ((p.drop 20).take 2) ++ ((p.drop 22).take 2) ++ ((p.drop 24).take 2) ++ ((p.drop 26).take 2) ++ ((p.drop 28).take 2) ++ ((p.drop 30).take 2) ++ ((p.drop 32).take 2) := by decide
  calc
    _ = _ := congrArg (fun l => l.all (rowCheck 3)) h
    _ = true := by simp only [List.all_append, chunk_3_0, chunk_3_2, chunk_3_4, chunk_3_6, chunk_3_8, chunk_3_10, chunk_3_12, chunk_3_14, chunk_3_16, chunk_3_18, chunk_3_20, chunk_3_22, chunk_3_24, chunk_3_26, chunk_3_28, chunk_3_30, chunk_3_32, Bool.true_and]

end Schlafli.Characteristic.Reindex
