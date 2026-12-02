import Schlafli.FourReindexPart1N0
import Schlafli.FourReindexPart1N1
import Schlafli.FourReindexPart1N2
import Schlafli.FourReindexPart1N3
import Schlafli.FourReindexPart1N4
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem all_1 : p.all (rowCheck 1) = true := by
  have h : p = ((p.drop 0).take 2) ++ ((p.drop 2).take 2) ++ ((p.drop 4).take 2) ++ ((p.drop 6).take 2) ++ ((p.drop 8).take 2) ++ ((p.drop 10).take 2) ++ ((p.drop 12).take 2) ++ ((p.drop 14).take 2) ++ ((p.drop 16).take 2) ++ ((p.drop 18).take 2) ++ ((p.drop 20).take 2) ++ ((p.drop 22).take 2) ++ ((p.drop 24).take 2) ++ ((p.drop 26).take 2) ++ ((p.drop 28).take 2) ++ ((p.drop 30).take 2) ++ ((p.drop 32).take 2) := by decide
  calc
    _ = _ := congrArg (fun l => l.all (rowCheck 1)) h
    _ = true := by simp only [List.all_append, chunk_1_0, chunk_1_2, chunk_1_4, chunk_1_6, chunk_1_8, chunk_1_10, chunk_1_12, chunk_1_14, chunk_1_16, chunk_1_18, chunk_1_20, chunk_1_22, chunk_1_24, chunk_1_26, chunk_1_28, chunk_1_30, chunk_1_32, Bool.true_and]

end Schlafli.Characteristic.Reindex
