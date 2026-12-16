import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk012

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay012

theorem chunk012_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 0 16 = true := by decide
theorem chunk012_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 0 16 = true := by decide
theorem chunk012_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 0 16 = true := by decide

theorem chunk012_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 16 16 = true := by decide
theorem chunk012_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 16 16 = true := by decide
theorem chunk012_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 16 16 = true := by decide

theorem chunk012_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 32 16 = true := by decide
theorem chunk012_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 32 16 = true := by decide
theorem chunk012_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 32 16 = true := by decide

theorem chunk012_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 48 16 = true := by decide
theorem chunk012_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 48 16 = true := by decide
theorem chunk012_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 48 16 = true := by decide

theorem chunk012_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 64 16 = true := by decide
theorem chunk012_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 64 16 = true := by decide
theorem chunk012_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 64 16 = true := by decide

theorem chunk012_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 80 16 = true := by decide
theorem chunk012_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 80 16 = true := by decide
theorem chunk012_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 80 16 = true := by decide

theorem chunk012_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 96 16 = true := by decide
theorem chunk012_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 96 16 = true := by decide
theorem chunk012_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 96 16 = true := by decide

theorem chunk012_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows012 112 16 = true := by decide
theorem chunk012_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows012
      Erdos23.LiftCertData.witnessCodes012 112 16 = true := by decide
theorem chunk012_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes012
      Erdos23.LiftCertData.cacheCodes012 112 16 = true := by decide

end Erdos23.LiftCertificateReplay012
