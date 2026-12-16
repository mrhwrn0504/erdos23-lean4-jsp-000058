import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk010

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay010

theorem chunk010_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 0 16 = true := by decide
theorem chunk010_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 0 16 = true := by decide
theorem chunk010_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 0 16 = true := by decide

theorem chunk010_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 16 16 = true := by decide
theorem chunk010_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 16 16 = true := by decide
theorem chunk010_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 16 16 = true := by decide

theorem chunk010_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 32 16 = true := by decide
theorem chunk010_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 32 16 = true := by decide
theorem chunk010_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 32 16 = true := by decide

theorem chunk010_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 48 16 = true := by decide
theorem chunk010_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 48 16 = true := by decide
theorem chunk010_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 48 16 = true := by decide

theorem chunk010_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 64 16 = true := by decide
theorem chunk010_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 64 16 = true := by decide
theorem chunk010_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 64 16 = true := by decide

theorem chunk010_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 80 16 = true := by decide
theorem chunk010_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 80 16 = true := by decide
theorem chunk010_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 80 16 = true := by decide

theorem chunk010_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 96 16 = true := by decide
theorem chunk010_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 96 16 = true := by decide
theorem chunk010_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 96 16 = true := by decide

theorem chunk010_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows010 112 16 = true := by decide
theorem chunk010_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows010
      Erdos23.LiftCertData.witnessCodes010 112 16 = true := by decide
theorem chunk010_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes010
      Erdos23.LiftCertData.cacheCodes010 112 16 = true := by decide

end Erdos23.LiftCertificateReplay010
