import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk003

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay003

theorem chunk003_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 0 16 = true := by decide
theorem chunk003_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 0 16 = true := by decide
theorem chunk003_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 0 16 = true := by decide

theorem chunk003_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 16 16 = true := by decide
theorem chunk003_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 16 16 = true := by decide
theorem chunk003_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 16 16 = true := by decide

theorem chunk003_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 32 16 = true := by decide
theorem chunk003_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 32 16 = true := by decide
theorem chunk003_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 32 16 = true := by decide

theorem chunk003_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 48 16 = true := by decide
theorem chunk003_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 48 16 = true := by decide
theorem chunk003_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 48 16 = true := by decide

theorem chunk003_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 64 16 = true := by decide
theorem chunk003_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 64 16 = true := by decide
theorem chunk003_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 64 16 = true := by decide

theorem chunk003_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 80 16 = true := by decide
theorem chunk003_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 80 16 = true := by decide
theorem chunk003_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 80 16 = true := by decide

theorem chunk003_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 96 16 = true := by decide
theorem chunk003_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 96 16 = true := by decide
theorem chunk003_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 96 16 = true := by decide

theorem chunk003_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows003 112 16 = true := by decide
theorem chunk003_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows003
      Erdos23.LiftCertData.witnessCodes003 112 16 = true := by decide
theorem chunk003_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes003
      Erdos23.LiftCertData.cacheCodes003 112 16 = true := by decide

end Erdos23.LiftCertificateReplay003
