import Schlafli.FourReindexData
namespace Schlafli.Characteristic.Reindex
open LongQuartic
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem chunk_1_0 : ((p.drop 0).take 2).all (rowCheck 1) = true := rfl
theorem chunk_1_2 : ((p.drop 2).take 2).all (rowCheck 1) = true := rfl
theorem chunk_1_4 : ((p.drop 4).take 2).all (rowCheck 1) = true := rfl
theorem chunk_1_6 : ((p.drop 6).take 2).all (rowCheck 1) = true := rfl
end Schlafli.Characteristic.Reindex
