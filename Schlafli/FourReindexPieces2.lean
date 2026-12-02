import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
private theorem chunk_2_0 : ((p.drop 0).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_2 : ((p.drop 2).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_4 : ((p.drop 4).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_6 : ((p.drop 6).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_8 : ((p.drop 8).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_10 : ((p.drop 10).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_12 : ((p.drop 12).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_14 : ((p.drop 14).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_16 : ((p.drop 16).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_18 : ((p.drop 18).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_20 : ((p.drop 20).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_22 : ((p.drop 22).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_24 : ((p.drop 24).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_26 : ((p.drop 26).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_28 : ((p.drop 28).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_30 : ((p.drop 30).take 2).all (rowCheck 2) = true := rfl
private theorem chunk_2_32 : ((p.drop 32).take 2).all (rowCheck 2) = true := rfl
theorem all_2 : p.all (rowCheck 2) = true := by
  have h : p = ((p.drop 0).take 2) ++ ((p.drop 2).take 2) ++ ((p.drop 4).take 2) ++ ((p.drop 6).take 2) ++ ((p.drop 8).take 2) ++ ((p.drop 10).take 2) ++ ((p.drop 12).take 2) ++ ((p.drop 14).take 2) ++ ((p.drop 16).take 2) ++ ((p.drop 18).take 2) ++ ((p.drop 20).take 2) ++ ((p.drop 22).take 2) ++ ((p.drop 24).take 2) ++ ((p.drop 26).take 2) ++ ((p.drop 28).take 2) ++ ((p.drop 30).take 2) ++ ((p.drop 32).take 2) := by decide
  calc
    _ = _ := congrArg (fun l => l.all (rowCheck 2)) h
    _ = true := by simp only [List.all_append, chunk_2_0, chunk_2_2, chunk_2_4, chunk_2_6, chunk_2_8, chunk_2_10, chunk_2_12, chunk_2_14, chunk_2_16, chunk_2_18, chunk_2_20, chunk_2_22, chunk_2_24, chunk_2_26, chunk_2_28, chunk_2_30, chunk_2_32, Bool.true_and]

end Schlafli.Characteristic.Reindex
