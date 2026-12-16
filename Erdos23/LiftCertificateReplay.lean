import Erdos23.LiftCertData.Chunk000

namespace Erdos23.LiftCertificateReplay

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def maskAdj (rows : Array Nat) (i j : Nat) : Bool :=
  (rows[i]! / 2 ^ j) % 2 == 1

def graphRowsValid (n : Nat) (rows : Array Nat) : Bool :=
  (rows.size == n) &&
  (rows.toList.all fun r => r < 2 ^ n) &&
  (List.range n).all (fun i => !(maskAdj rows i i)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j => maskAdj rows i j == maskAdj rows j i)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      (List.range n).all (fun k =>
        !(maskAdj rows i j && maskAdj rows j k && maskAdj rows i k))))

def skipVertex (deleted index : Nat) : Nat :=
  if index < deleted then index else index + 1

def base9Digit (code index : Nat) : Nat := code / 9 ^ index % 9

def base9PermutationCodeValid (code : Nat) : Bool :=
  (code < 9 ^ 9) &&
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      (i == j) || (base9Digit code i != base9Digit code j)))

def packedRow (code : Nat) : Nat := code / 9 ^ 9

def packedPermutation (code : Nat) : Nat := code % 9 ^ 9

def deletionWitnessValid (source : Array Nat) (deleted packed : Nat) : Bool :=
  let row := packedRow packed
  let permutation := packedPermutation packed
  (source.size == 10) &&
  (deleted < 10) &&
  (row < Erdos23.LiftCertData.order9Rows.size) &&
  base9PermutationCodeValid permutation &&
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      maskAdj source (skipVertex deleted i) (skipVertex deleted j) ==
        maskAdj Erdos23.LiftCertData.order9Rows[row]!
          (base9Digit permutation i) (base9Digit permutation j)))

def sourceRangeRowsValid (sources : Array (Array Nat))
    (start length : Nat) : Bool :=
  (List.range length).all (fun offset =>
    graphRowsValid 10 sources[start + offset]!)

def sourceRangeWitnessesValid (sources witnesses : Array (Array Nat))
    (start length : Nat) : Bool :=
  (List.range length).all (fun offset =>
    let index := start + offset
    let source := sources[index]!
    let ws := witnesses[index]!
    (ws.size == 10) &&
    (List.range 10).all (fun deleted =>
      deletionWitnessValid source deleted ws[deleted]!))

def witnessRowCount (witnesses : Array Nat) (row : Nat) : Nat :=
  ((List.range witnesses.size).filter fun deleted =>
    packedRow witnesses[deleted]! == row).length

def expectedColumnCache (witnesses : Array Nat) (localColumn : Nat) : List Nat :=
  (List.range witnesses.size).filterMap fun deleted =>
    let row := packedRow witnesses[deleted]!
    let firstOccurrence := (List.range deleted).all fun earlier =>
      packedRow witnesses[earlier]! != row
    if firstOccurrence then
      some (row * 128 * 11 + localColumn * 11 + witnessRowCount witnesses row)
    else none

def observedColumnCache (codes : Array Nat) (localColumn : Nat) : List Nat :=
  codes.toList.filter fun code => (code % (128 * 11)) / 11 == localColumn

def columnCacheMatches (witnesses : Array Nat) (codes : Array Nat)
    (localColumn : Nat) : Bool :=
  let expected := expectedColumnCache witnesses localColumn
  let observed := observedColumnCache codes localColumn
  decide (expected.length == observed.length &&
    expected.all observed.contains && observed.all expected.contains)

def sourceRangeCacheMatches (witnesses : Array (Array Nat))
    (codes : Array Nat) (start length : Nat) : Bool :=
  (List.range length).all (fun offset =>
    let localColumn := start + offset
    columnCacheMatches witnesses[localColumn]! codes localColumn)

theorem chunk000_sources_batch_00 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 0 16 = true := by decide
theorem chunk000_witnesses_batch_00 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 0 16 = true := by decide
theorem chunk000_cache_batch_00 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 0 16 = true := by decide

theorem chunk000_sources_batch_01 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 16 16 = true := by decide
theorem chunk000_witnesses_batch_01 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 16 16 = true := by decide
theorem chunk000_cache_batch_01 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 16 16 = true := by decide

theorem chunk000_sources_batch_02 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 32 16 = true := by decide
theorem chunk000_witnesses_batch_02 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 32 16 = true := by decide
theorem chunk000_cache_batch_02 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 32 16 = true := by decide

theorem chunk000_sources_batch_03 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 48 16 = true := by decide
theorem chunk000_witnesses_batch_03 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 48 16 = true := by decide
theorem chunk000_cache_batch_03 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 48 16 = true := by decide

theorem chunk000_sources_batch_04 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 64 16 = true := by decide
theorem chunk000_witnesses_batch_04 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 64 16 = true := by decide
theorem chunk000_cache_batch_04 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 64 16 = true := by decide

theorem chunk000_sources_batch_05 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 80 16 = true := by decide
theorem chunk000_witnesses_batch_05 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 80 16 = true := by decide
theorem chunk000_cache_batch_05 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 80 16 = true := by decide

theorem chunk000_sources_batch_06 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 96 16 = true := by decide
theorem chunk000_witnesses_batch_06 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 96 16 = true := by decide
theorem chunk000_cache_batch_06 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 96 16 = true := by decide

theorem chunk000_sources_batch_07 :
    sourceRangeRowsValid Erdos23.LiftCertData.sourceRows000 112 16 = true := by decide
theorem chunk000_witnesses_batch_07 :
    sourceRangeWitnessesValid Erdos23.LiftCertData.sourceRows000
      Erdos23.LiftCertData.witnessCodes000 112 16 = true := by decide
theorem chunk000_cache_batch_07 :
    sourceRangeCacheMatches Erdos23.LiftCertData.witnessCodes000
      Erdos23.LiftCertData.cacheCodes000 112 16 = true := by decide

end Erdos23.LiftCertificateReplay
