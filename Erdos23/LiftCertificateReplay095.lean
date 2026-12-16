import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk095

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay095

theorem chunk095_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows095 0 12 = true := by decide
theorem chunk095_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows095
      Erdos23.LiftCertData.witnessCodes095 0 12 = true := by decide
theorem chunk095_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes095
      Erdos23.LiftCertData.cacheCodes095 0 12 = true := by decide

end Erdos23.LiftCertificateReplay095
