import Erdos23.LiftCertificateReplay
import Erdos23.LiftCertData.Chunk004

namespace Erdos23.LiftCertificateReplayFast
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Erdos23.LiftCertificateReplay

def fastMaskAdj (rows : Array Nat) (i j : Nat) : Bool :=
  Nat.testBit rows[i]! j

def fastGraphRowsValid (n : Nat) (rows : Array Nat) : Bool :=
  (rows.size == n) &&
  (rows.toList.all fun r => r < 2 ^ n) &&
  (List.range n).all (fun i => !(fastMaskAdj rows i i)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j => fastMaskAdj rows i j == fastMaskAdj rows j i)) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      (!fastMaskAdj rows i j) || Nat.land rows[i]! rows[j]! == 0))

def fastDeletionWitnessValid (source : Array Nat) (deleted packed : Nat) : Bool :=
  let row := packedRow packed
  let permutation := packedPermutation packed
  let target := Erdos23.LiftCertData.order9Rows[row]!
  (source.size == 10) &&
  (deleted < 10) &&
  (row < Erdos23.LiftCertData.order9Rows.size) &&
  base9PermutationCodeValid permutation &&
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      fastMaskAdj source (skipVertex deleted i) (skipVertex deleted j) ==
        fastMaskAdj target (base9Digit permutation i)
          (base9Digit permutation j)))

def fastWitnessesValid16 : Bool :=
  (List.range 16).all (fun i =>
    (List.range 10).all (fun deleted =>
      fastDeletionWitnessValid Erdos23.LiftCertData.sourceRows004[i]!
        deleted Erdos23.LiftCertData.witnessCodes004[i]![deleted]!))

def fastRowsValid16 : Bool :=
  (List.range 16).all (fun i => fastGraphRowsValid 10
    Erdos23.LiftCertData.sourceRows004[i]!)

theorem fast_rows_first16 : fastRowsValid16 = true := by decide
theorem fast_witnesses_first16 : fastWitnessesValid16 = true := by decide
theorem original_checker_rows_first16 :
    Erdos23.LiftCertificateReplay.sourceRangeRowsValid
      Erdos23.LiftCertData.sourceRows004 0 16 = true := by decide
theorem original_checker_witnesses_first16 :
    Erdos23.LiftCertificateReplay.sourceRangeWitnessesValid
      Erdos23.LiftCertData.sourceRows004 Erdos23.LiftCertData.witnessCodes004
      0 16 = true := by decide
#print axioms fast_rows_first16
#print axioms fast_witnesses_first16
#print axioms original_checker_rows_first16
#print axioms original_checker_witnesses_first16
end Erdos23.LiftCertificateReplayFast
