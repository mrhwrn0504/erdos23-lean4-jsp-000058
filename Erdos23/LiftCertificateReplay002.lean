import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk002

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay002

theorem chunk002_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 0 16 = true := by decide
theorem chunk002_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 0 16 = true := by decide
theorem chunk002_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 0 16 = true := by decide

theorem chunk002_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 16 16 = true := by decide
theorem chunk002_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 16 16 = true := by decide
theorem chunk002_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 16 16 = true := by decide

theorem chunk002_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 32 16 = true := by decide
theorem chunk002_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 32 16 = true := by decide
theorem chunk002_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 32 16 = true := by decide

theorem chunk002_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 48 16 = true := by decide
theorem chunk002_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 48 16 = true := by decide
theorem chunk002_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 48 16 = true := by decide

theorem chunk002_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 64 16 = true := by decide
theorem chunk002_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 64 16 = true := by decide
theorem chunk002_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 64 16 = true := by decide

theorem chunk002_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 80 16 = true := by decide
theorem chunk002_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 80 16 = true := by decide
theorem chunk002_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 80 16 = true := by decide

theorem chunk002_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 96 16 = true := by decide
theorem chunk002_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 96 16 = true := by decide
theorem chunk002_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 96 16 = true := by decide

theorem chunk002_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows002 112 16 = true := by decide
theorem chunk002_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows002
      Erdos23.LiftCertData.witnessCodes002 112 16 = true := by decide
theorem chunk002_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes002
      Erdos23.LiftCertData.cacheCodes002 112 16 = true := by decide

end Erdos23.LiftCertificateReplay002
