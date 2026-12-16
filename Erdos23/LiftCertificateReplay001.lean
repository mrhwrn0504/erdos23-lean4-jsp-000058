import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk001

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay001

theorem chunk001_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 0 16 = true := by decide
theorem chunk001_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 0 16 = true := by decide
theorem chunk001_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 0 16 = true := by decide

theorem chunk001_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 16 16 = true := by decide
theorem chunk001_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 16 16 = true := by decide
theorem chunk001_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 16 16 = true := by decide

theorem chunk001_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 32 16 = true := by decide
theorem chunk001_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 32 16 = true := by decide
theorem chunk001_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 32 16 = true := by decide

theorem chunk001_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 48 16 = true := by decide
theorem chunk001_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 48 16 = true := by decide
theorem chunk001_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 48 16 = true := by decide

theorem chunk001_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 64 16 = true := by decide
theorem chunk001_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 64 16 = true := by decide
theorem chunk001_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 64 16 = true := by decide

theorem chunk001_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 80 16 = true := by decide
theorem chunk001_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 80 16 = true := by decide
theorem chunk001_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 80 16 = true := by decide

theorem chunk001_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 96 16 = true := by decide
theorem chunk001_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 96 16 = true := by decide
theorem chunk001_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 96 16 = true := by decide

theorem chunk001_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows001 112 16 = true := by decide
theorem chunk001_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows001
      Erdos23.LiftCertData.witnessCodes001 112 16 = true := by decide
theorem chunk001_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes001
      Erdos23.LiftCertData.cacheCodes001 112 16 = true := by decide

end Erdos23.LiftCertificateReplay001
