import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_0_0 : ((p.drop 0).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_2 : ((p.drop 2).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_4 : ((p.drop 4).take 2).all (rowCheck 0) = true := rfl
theorem chunk_0_6 : ((p.drop 6).take 2).all (rowCheck 0) = true := rfl
end Schlafli.Characteristic.Reindex
