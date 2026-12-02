import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_0_16 : ((p.drop 16).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_18 : ((p.drop 18).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_20 : ((p.drop 20).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_22 : ((p.drop 22).take 2).all (rowCheck 0) = true := rfl
end Schlafli.Characteristic.Reindex
