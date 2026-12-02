import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_0_8 : ((p.drop 8).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_10 : ((p.drop 10).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_12 : ((p.drop 12).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_14 : ((p.drop 14).take 2).all (rowCheck 0) = true := rfl
end Schlafli.Characteristic.Reindex
