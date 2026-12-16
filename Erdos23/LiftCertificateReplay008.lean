import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk008

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Erdos23.LiftCertificateReplay008

theorem chunk008_sources_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 0 16 = true := by decide
theorem chunk008_witnesses_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 0 16 = true := by decide
theorem chunk008_cache_batch_00 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 0 16 = true := by decide

theorem chunk008_sources_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 16 16 = true := by decide
theorem chunk008_witnesses_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 16 16 = true := by decide
theorem chunk008_cache_batch_01 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 16 16 = true := by decide

theorem chunk008_sources_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 32 16 = true := by decide
theorem chunk008_witnesses_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 32 16 = true := by decide
theorem chunk008_cache_batch_02 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 32 16 = true := by decide

theorem chunk008_sources_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 48 16 = true := by decide
theorem chunk008_witnesses_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 48 16 = true := by decide
theorem chunk008_cache_batch_03 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 48 16 = true := by decide

theorem chunk008_sources_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 64 16 = true := by decide
theorem chunk008_witnesses_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 64 16 = true := by decide
theorem chunk008_cache_batch_04 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 64 16 = true := by decide

theorem chunk008_sources_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 80 16 = true := by decide
theorem chunk008_witnesses_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 80 16 = true := by decide
theorem chunk008_cache_batch_05 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 80 16 = true := by decide

theorem chunk008_sources_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 96 16 = true := by decide
theorem chunk008_witnesses_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 96 16 = true := by decide
theorem chunk008_cache_batch_06 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 96 16 = true := by decide

theorem chunk008_sources_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid Erdos23.LiftCertData.sourceRows008 112 16 = true := by decide
theorem chunk008_witnesses_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows008
      Erdos23.LiftCertData.witnessCodes008 112 16 = true := by decide
theorem chunk008_cache_batch_07 :
    Erdos23.LiftCertificateReplay.sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes008
      Erdos23.LiftCertData.cacheCodes008 112 16 = true := by decide

end Erdos23.LiftCertificateReplay008
