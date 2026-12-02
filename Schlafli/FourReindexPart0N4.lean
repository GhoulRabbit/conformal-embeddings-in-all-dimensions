import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_0_32 : ((p.drop 32).take 2).all (rowCheck 0) = true := rfl
end Schlafli.Characteristic.Reindex
