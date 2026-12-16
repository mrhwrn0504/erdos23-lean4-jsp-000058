import Erdos23.Loc6RootTypes
import Mathlib.Data.Fintype.Perm

namespace Erdos23

/-- Coordinate order recovered by the independent exact loc6 block replayer.
Entry i gives the stored coordinate corresponding to reconstructed flag i. -/
def loc6StoredCoordinatePermutations : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
   [0, 3, 6, 9, 1, 4, 7, 10, 2, 5, 8, 11],
   [0, 5, 2, 7, 3, 8, 4, 9, 1, 6],
   [0, 1, 2, 3, 4, 5, 6, 7, 8],
   [0, 3, 5, 7, 1, 6, 2, 4],
   [0, 1, 2, 3, 4, 5, 6],
   [0, 2, 3, 4, 5, 6, 7, 8, 1],
   [0, 1, 2, 3, 5, 6, 7, 8, 4, 9, 10, 11, 12, 13, 14],
   [0, 1, 2, 3, 5, 6, 4, 7, 8, 9],
   [0, 1, 2]]

def loc6StoredBlockDimensions : List Nat := [16, 12, 10, 9, 8, 7, 9, 15, 10, 3]

theorem loc6_stored_alignment_certificate_valid :
    ∀ b, b < 10 →
      (loc6StoredCoordinatePermutations[b]!).length = loc6StoredBlockDimensions[b]! ∧
      (loc6StoredCoordinatePermutations[b]!).Nodup ∧
      ∀ c ∈ loc6StoredCoordinatePermutations[b]!, c < loc6StoredBlockDimensions[b]! := by
  decide +kernel

structure Loc6FlagBlock where
  rootRows : List Nat
  flags : List (List Nat × Nat)
  deriving DecidableEq

/-- Root types and canonical one-flag codes reconstructed for the ten shared
loc6 blocks. -/
def loc6StoredFlagBlocks : List Loc6FlagBlock :=
[
  { rootRows := [0, 0, 0, 0], flags := [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([5], 0), ([6], 0), ([7], 0), ([8], 0), ([9], 0), ([10], 0), ([11], 0), ([12], 0), ([13], 0), ([14], 0), ([15], 0)] },
  { rootRows := [0, 0, 8, 4], flags := [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([5], 0), ([6], 0), ([7], 0), ([8], 0), ([9], 0), ([10], 0), ([11], 0)] },
  { rootRows := [0, 8, 8, 6], flags := [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([5], 0), ([6], 0), ([7], 0), ([8], 0), ([9], 0)] },
  { rootRows := [2, 1, 8, 4], flags := [([0], 0), ([1], 0), ([2], 0), ([4], 0), ([5], 0), ([6], 0), ([8], 0), ([9], 0), ([10], 0)] },
  { rootRows := [4, 8, 9, 6], flags := [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([6], 0), ([8], 0), ([9], 0)] },
  { rootRows := [6, 9, 9, 6], flags := [([0], 0), ([1], 0), ([2], 0), ([4], 0), ([6], 0), ([8], 0), ([9], 0)] },
  { rootRows := [8, 8, 8, 7], flags := [([0], 0), ([1], 0), ([2], 0), ([3], 0), ([4], 0), ([5], 0), ([6], 0), ([7], 0), ([8], 0)] },
  { rootRows := [0, 0], flags := [([0, 0], 0), ([0, 0], 1), ([0, 1], 0), ([0, 1], 1), ([0, 2], 0), ([0, 2], 1), ([0, 3], 0), ([0, 3], 1), ([1, 1], 0), ([1, 2], 0), ([1, 2], 1), ([1, 3], 0), ([2, 2], 0), ([2, 3], 0), ([3, 3], 0)] },
  { rootRows := [2, 1], flags := [([0, 0], 0), ([0, 0], 1), ([0, 1], 0), ([0, 1], 1), ([0, 2], 0), ([0, 2], 1), ([1, 1], 0), ([1, 2], 0), ([1, 2], 1), ([2, 2], 0)] },
  { rootRows := [], flags := [([0, 0, 0], 0), ([0, 0, 0], 1), ([0, 0, 0], 3)] }
]

def loc6StoredFlagDimensions : List Nat := [16, 12, 10, 9, 8, 7, 9, 15, 10, 3]

theorem loc6_stored_flag_dimensions :
    loc6StoredFlagBlocks.length = 10 ∧
    loc6StoredFlagDimensions = loc6StoredFlagBlocks.map (fun b => b.flags.length) := by
  decide +kernel

theorem loc6_stored_flag_code_shapes :
    ∀ b ∈ loc6StoredFlagBlocks, b.flags.Nodup ∧
      ∀ f ∈ b.flags,
        f.1.length = (6-b.rootRows.length)/2 ∧
        (∀ x ∈ f.1, x < 2^b.rootRows.length) ∧
        f.2 < 2^(((6-b.rootRows.length)/2)*((6-b.rootRows.length)/2-1)/2) := by
  decide +kernel

def loc6FlagAdj (b : Loc6FlagBlock) (f : List Nat × Nat) (u v : Nat) : Bool :=
  let k := b.rootRows.length
  let q := f.1.length
  if u < k then
    if v < k then (b.rootRows.getD u 0).testBit v
    else (f.1.getD (v-k) 0).testBit u
  else if v < k then (f.1.getD (u-k) 0).testBit v
  else if u = v then false
  else
    let a := u-k
    let c := v-k
    let i := min a c
    let j := max a c
    f.2.testBit (i*(2*q-i-1)/2 + (j-i-1))

def loc6FlagTriangleFree (b : Loc6FlagBlock) (f : List Nat × Nat) : Bool :=
  decide (∀ u v w : Fin (b.rootRows.length + f.1.length),
    ¬ (loc6FlagAdj b f u.val v.val = true ∧
       loc6FlagAdj b f v.val w.val = true ∧
       loc6FlagAdj b f u.val w.val = true))

theorem loc6_stored_flags_triangle_free :
    ∀ b ∈ loc6StoredFlagBlocks, ∀ f ∈ b.flags,
      loc6FlagTriangleFree b f = true := by
  decide +kernel

def loc6FlagEdgeIndex (q i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a*(2*q-a-1)/2 + (b-a-1)

def loc6PermuteFlag (q : Nat) (f : List Nat × Nat)
    (p : Equiv.Perm (Fin q)) : List Nat × Nat :=
  (List.ofFn fun i : Fin q => f.1.getD (p i).val 0,
    ∑ i : Fin q, ∑ j : Fin q,
      if i.val < j.val ∧
        f.2.testBit (loc6FlagEdgeIndex q (p i).val (p j).val)
      then 2^(loc6FlagEdgeIndex q i.val j.val) else 0)

def loc6NatListLexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if b < a then false else loc6NatListLexLE as bs

def loc6FlagLexLE (f g : List Nat × Nat) : Bool :=
  if loc6NatListLexLE f.1 g.1 then
    if loc6NatListLexLE g.1 f.1 then f.2 ≤ g.2 else true
  else false

theorem loc6_stored_flags_canonical :
    ∀ b ∈ loc6StoredFlagBlocks, ∀ f ∈ b.flags,
      ∀ p : Equiv.Perm (Fin f.1.length),
        loc6FlagLexLE f (loc6PermuteFlag f.1.length f p) = true := by
  decide +kernel

def loc6DecodeFlag (b : Loc6FlagBlock) (code : Nat) : List Nat × Nat :=
  let k := b.rootRows.length
  let q := (6-k)/2
  let m := q*(q-1)/2
  ((List.range q).map fun i =>
      (code / 2^(m+k*(q-1-i))) % 2^k,
    code % 2^m)

def loc6AllCanonicalTriangleFreeFlags (b : Loc6FlagBlock) :
    Finset (List Nat × Nat) :=
  ((Finset.range (2^(b.rootRows.length*((6-b.rootRows.length)/2) +
      ((6-b.rootRows.length)/2)*((6-b.rootRows.length)/2-1)/2))).image
      (loc6DecodeFlag b)).filter fun f =>
        loc6FlagTriangleFree b f &&
          (∀ p : Equiv.Perm (Fin f.1.length),
            loc6FlagLexLE f (loc6PermuteFlag f.1.length f p) = true)

def loc6RootFlagAdj (b : Loc6FlagBlock) (u v : Nat) : Bool :=
  (b.rootRows.getD u 0).testBit v

theorem loc6_stored_root_rows_valid :
    ∀ b ∈ loc6StoredFlagBlocks,
      (∀ u : Fin b.rootRows.length,
        (b.rootRows.getD u.val 0) < 2^b.rootRows.length) ∧
      (∀ u : Fin b.rootRows.length,
        loc6RootFlagAdj b u.val u.val = false) ∧
      (∀ u v : Fin b.rootRows.length,
        loc6RootFlagAdj b u.val v.val = loc6RootFlagAdj b v.val u.val) ∧
      (∀ u v w : Fin b.rootRows.length,
        ¬ (loc6RootFlagAdj b u.val v.val = true ∧
           loc6RootFlagAdj b v.val w.val = true ∧
           loc6RootFlagAdj b u.val w.val = true)) := by
  decide +kernel

theorem loc6_stored_flags_exhaust_canonical_triangle_free :
    ∀ b ∈ loc6StoredFlagBlocks,
      b.flags.toFinset = loc6AllCanonicalTriangleFreeFlags b := by
  decide +kernel

end Erdos23
