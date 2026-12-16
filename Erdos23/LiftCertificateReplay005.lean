import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk005

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay005

theorem chunk005_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 0 16 = true := by decide
theorem chunk005_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 0 16 = true := by decide
theorem chunk005_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 0 16 = true := by decide

theorem chunk005_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 16 16 = true := by decide
theorem chunk005_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 16 16 = true := by decide
theorem chunk005_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 16 16 = true := by decide

theorem chunk005_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 32 16 = true := by decide
theorem chunk005_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 32 16 = true := by decide
theorem chunk005_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 32 16 = true := by decide

theorem chunk005_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 48 16 = true := by decide
theorem chunk005_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 48 16 = true := by decide
theorem chunk005_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 48 16 = true := by decide

theorem chunk005_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 64 16 = true := by decide
theorem chunk005_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 64 16 = true := by decide
theorem chunk005_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 64 16 = true := by decide

theorem chunk005_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 80 16 = true := by decide
theorem chunk005_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 80 16 = true := by decide
theorem chunk005_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 80 16 = true := by decide

theorem chunk005_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 96 16 = true := by decide
theorem chunk005_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 96 16 = true := by decide
theorem chunk005_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 96 16 = true := by decide

theorem chunk005_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows005 112 16 = true := by decide
theorem chunk005_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows005
      Erdos23.LiftCertData.witnessCodes005 112 16 = true := by decide
theorem chunk005_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes005
      Erdos23.LiftCertData.cacheCodes005 112 16 = true := by decide

end Erdos23.LiftCertificateReplay005
