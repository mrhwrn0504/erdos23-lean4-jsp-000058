import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk080

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay080

theorem chunk080_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 0 16 = true := by decide
theorem chunk080_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 0 16 = true := by decide
theorem chunk080_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 0 16 = true := by decide

theorem chunk080_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 16 16 = true := by decide
theorem chunk080_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 16 16 = true := by decide
theorem chunk080_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 16 16 = true := by decide

theorem chunk080_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 32 16 = true := by decide
theorem chunk080_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 32 16 = true := by decide
theorem chunk080_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 32 16 = true := by decide

theorem chunk080_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 48 16 = true := by decide
theorem chunk080_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 48 16 = true := by decide
theorem chunk080_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 48 16 = true := by decide

theorem chunk080_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 64 16 = true := by decide
theorem chunk080_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 64 16 = true := by decide
theorem chunk080_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 64 16 = true := by decide

theorem chunk080_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 80 16 = true := by decide
theorem chunk080_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 80 16 = true := by decide
theorem chunk080_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 80 16 = true := by decide

theorem chunk080_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 96 16 = true := by decide
theorem chunk080_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 96 16 = true := by decide
theorem chunk080_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 96 16 = true := by decide

theorem chunk080_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows080 112 16 = true := by decide
theorem chunk080_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows080
      Erdos23.LiftCertData.witnessCodes080 112 16 = true := by decide
theorem chunk080_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes080
      Erdos23.LiftCertData.cacheCodes080 112 16 = true := by decide

end Erdos23.LiftCertificateReplay080
