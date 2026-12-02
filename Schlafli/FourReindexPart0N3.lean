import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_0_24 : ((p.drop 24).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_26 : ((p.drop 26).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_28 : ((p.drop 28).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_30 : ((p.drop 30).take 2).all (rowCheck 0) = true := rfl
end Schlafli.Characteristic.Reindex
