import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk006

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay006

theorem chunk006_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 0 16 = true := by decide
theorem chunk006_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 0 16 = true := by decide
theorem chunk006_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 0 16 = true := by decide

theorem chunk006_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 16 16 = true := by decide
theorem chunk006_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 16 16 = true := by decide
theorem chunk006_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 16 16 = true := by decide

theorem chunk006_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 32 16 = true := by decide
theorem chunk006_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 32 16 = true := by decide
theorem chunk006_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 32 16 = true := by decide

theorem chunk006_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 48 16 = true := by decide
theorem chunk006_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 48 16 = true := by decide
theorem chunk006_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 48 16 = true := by decide

theorem chunk006_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 64 16 = true := by decide
theorem chunk006_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 64 16 = true := by decide
theorem chunk006_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 64 16 = true := by decide

theorem chunk006_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 80 16 = true := by decide
theorem chunk006_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 80 16 = true := by decide
theorem chunk006_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 80 16 = true := by decide

theorem chunk006_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 96 16 = true := by decide
theorem chunk006_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 96 16 = true := by decide
theorem chunk006_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 96 16 = true := by decide

theorem chunk006_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows006 112 16 = true := by decide
theorem chunk006_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows006
      Erdos23.LiftCertData.witnessCodes006 112 16 = true := by decide
theorem chunk006_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes006
      Erdos23.LiftCertData.cacheCodes006 112 16 = true := by decide

end Erdos23.LiftCertificateReplay006
