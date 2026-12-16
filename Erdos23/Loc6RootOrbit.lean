import Erdos23.Loc6RootTypes
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Colex

set_option maxRecDepth 20000

namespace Erdos23

/-- The index of the unordered edge {i,j} in lexicographic order on the
15 edges of the six-vertex complete graph. -/
def loc6EdgeIndex (i j : Loc6Vertex) : Nat :=
  if i.val < j.val then
    i.val * 5 - i.val * (i.val - 1) / 2 + (j.val - i.val - 1)
  else
    j.val * 5 - j.val * (j.val - 1) / 2 + (i.val - j.val - 1)

/-- Decode one bit of a 15-bit simple-graph encoding. -/
def loc6MaskAdj (m : Nat) (i j : Loc6Vertex) : Bool :=
  if i = j then false else m.testBit (loc6EdgeIndex i j)

/-- Encode a symmetric adjacency relation as its 15-bit edge mask. -/
def loc6MaskFromAdj (adj : Loc6Vertex → Loc6Vertex → Bool) : Nat :=
  ∑ i : Loc6Vertex, ∑ j : Loc6Vertex,
    if i.val < j.val ∧ adj i j then 2 ^ loc6EdgeIndex i j else 0

/-- The edge mask of one of the 38 stored root representatives. -/
def loc6RootMask (r : Loc6RootId) : Nat :=
  loc6MaskFromAdj (loc6RootAdj r)

/-- Relabel a six-vertex graph by a permutation of its vertices. -/
def loc6RelabelMask (m : Nat) (p : Equiv.Perm Loc6Vertex) : Nat :=
  loc6MaskFromAdj (fun i j => loc6MaskAdj m (p i) (p j))

/-- The number of relabelings that preserve one root mask. -/
def loc6RootAutomorphismCount (r : Loc6RootId) : Nat :=
  ∑ p : Equiv.Perm Loc6Vertex,
    if loc6RelabelMask (loc6RootMask r) p = loc6RootMask r then 1 else 0

/-- A 15-bit graph mask is triangle-free when no three vertices form a
triangle in its decoded adjacency relation. -/
def loc6MaskTriangleFree (m : Nat) : Bool :=
  decide (∀ i j k : Loc6Vertex,
    ¬ (loc6MaskAdj m i j = true ∧
       loc6MaskAdj m j k = true ∧
       loc6MaskAdj m k i = true))

/- Exact count of triangle-free edge masks in the first 1024-mask block.
This is the first block of the 15-edge encoding, not a completeness theorem. -/
set_option maxHeartbeats 0 in
theorem loc6_triangle_free_mask_count_block_zero :
    ((Finset.range 1024).filter (fun m => loc6MaskTriangleFree m = true)).card = 544 := by
  decide

/- Exact triangle-free counts in consecutive blocks of 1024 masks. -/
def loc6TriangleFreeMaskBlockCounts : List Nat :=
  [544, 358, 358, 275, 358, 151, 235, 105,
   358, 235, 151, 105, 275, 105, 105, 84,
   337, 256, 256, 0, 256, 124, 189, 0,
   256, 189, 124, 0, 0, 0, 0, 0]

theorem loc6_trianglefree_mask_block_counts_length :
    loc6TriangleFreeMaskBlockCounts.length = 32 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem loc6_trianglefree_mask_count_block (b : Fin 32) :
    ((Finset.range 1024).filter
      (fun m => loc6MaskTriangleFree (b.val * 1024 + m) = true)).card =
      loc6TriangleFreeMaskBlockCounts[b.val]! := by
  fin_cases b <;> decide +kernel

theorem loc6_trianglefree_mask_block_counts_sum :
    loc6TriangleFreeMaskBlockCounts.sum = 5789 := by
  decide +kernel

theorem loc6_trianglefree_mask_block_decomposition (m : Nat)
    (hm : m < 2 ^ 15) :
    ∃ b : Fin 32, ∃ t : Fin 1024, m = b.val * 1024 + t.val := by
  have hpow : 2 ^ 15 = 32768 := by decide
  have hm' : m < 32768 := by omega
  have hquot : m / 1024 < 32 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)).2
    omega
  have hrem : m % 1024 < 1024 := Nat.mod_lt _ (by decide)
  refine ⟨⟨m / 1024, hquot⟩, ⟨m % 1024, hrem⟩, ?_⟩
  change m = (m / 1024) * 1024 + m % 1024
  calc
    m = m % 1024 + 1024 * (m / 1024) := (Nat.mod_add_div _ _).symm
    _ = (m / 1024) * 1024 + m % 1024 := by omega

theorem loc6_trianglefree_mask_block_decomposition_unique
    (b b' : Fin 32) (t t' : Fin 1024)
    (h : b.val * 1024 + t.val = b'.val * 1024 + t'.val) :
    b = b' ∧ t = t' := by
  have hb := b.isLt
  have hb' := b'.isLt
  have ht := t.isLt
  have ht' := t'.isLt
  have hval : b.val = b'.val ∧ t.val = t'.val := by omega
  exact ⟨Fin.ext hval.1, Fin.ext hval.2⟩

/-- Reindex all 15-bit masks by their block number and within-block offset. -/
def loc6MaskBlockEquiv : Fin 32768 ≃ Fin 32 × Fin 1024 where
  toFun m :=
    (⟨m.val / 1024, by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)).2
      omega⟩,
     ⟨m.val % 1024, Nat.mod_lt _ (by decide)⟩)
  invFun p := ⟨p.1.val * 1024 + p.2.val, by omega⟩
  left_inv m := by
    apply Fin.ext
    change m.val / 1024 * 1024 + m.val % 1024 = m.val
    omega
  right_inv p := by
    rcases p with ⟨b, t⟩
    apply Prod.ext
    · apply Fin.ext
      change (b.val * 1024 + t.val) / 1024 = b.val
      rw [Nat.mul_comm b.val 1024]
      rw [Nat.mul_add_div (by decide : 0 < 1024)]
      simp [Nat.div_eq_of_lt t.isLt]
    · apply Fin.ext
      change (b.val * 1024 + t.val) % 1024 = t.val
      rw [Nat.mul_comm b.val 1024]
      rw [Nat.add_comm (1024 * b.val) t.val]
      rw [Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt t.isLt

private abbrev Loc6TFMask :=
  {m : Fin 32768 // loc6MaskTriangleFree m.val = true}

private abbrev Loc6TFPairSubtype (q : Fin 32 × Fin 1024 → Prop) :=
  {p : Fin 32 × Fin 1024 // q p}

private abbrev Loc6TFFiber (b : Fin 32) :=
  {t : Fin 1024 // loc6MaskTriangleFree (b.val * 1024 + t.val) = true}

private abbrev Loc6TFBlocks := Σ b : Fin 32, Loc6TFFiber b

private def loc6MaskBlockTriangleFreeEquiv : Loc6TFMask ≃ Loc6TFBlocks := by
  let q : Fin 32 × Fin 1024 → Prop := fun p =>
    loc6MaskTriangleFree (p.1.val * 1024 + p.2.val) = true
  have hq : ∀ m : Fin 32768,
      (loc6MaskTriangleFree m.val = true) ↔ q (loc6MaskBlockEquiv m) := by
    intro m
    have heq : m.val = (loc6MaskBlockEquiv m).1.val * 1024 +
        (loc6MaskBlockEquiv m).2.val := by
      have hh := congrArg Fin.val (loc6MaskBlockEquiv.left_inv m)
      simpa [loc6MaskBlockEquiv] using hh.symm
    simp [q, heq]
  let e1 : Loc6TFMask ≃ Loc6TFPairSubtype q :=
    Equiv.subtypeEquiv loc6MaskBlockEquiv hq
  let e2 : Loc6TFPairSubtype q ≃ Loc6TFBlocks := {
    toFun := fun p => ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
    invFun := fun p => ⟨(p.1, p.2.val), p.2.property⟩
    left_inv := by intro p; cases p; rfl
    right_inv := by intro p; cases p; rfl
  }
  exact e1.trans e2

private theorem loc6_trianglefree_mask_fiber_count (b : Fin 32) :
    Fintype.card (Loc6TFFiber b) =
      ((Finset.range 1024).filter
        (fun t => loc6MaskTriangleFree (b.val * 1024 + t) = true)).card := by
  rw [Fintype.card_subtype]
  change (Finset.univ.filter
      (fun t : Fin 1024 => loc6MaskTriangleFree (b.val * 1024 + t.val) = true)).card = _
  apply Finset.card_bij (fun x _ => x.val)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨_, hp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, hp⟩
  · intro x hx y hy heq
    exact Fin.ext heq
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨hylt, hp⟩
    refine ⟨⟨y, Finset.mem_range.mp hylt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact hp

/-- Exactly 5,789 of the 32,768 labeled six-vertex graph masks are triangle-free. -/
theorem loc6_trianglefree_mask_count_all :
    ((Finset.range 32768).filter
      (fun m => loc6MaskTriangleFree m = true)).card = 5789 := by
  have hsub : Fintype.card Loc6TFMask =
      ((Finset.range 32768).filter
        (fun m => loc6MaskTriangleFree m = true)).card := by
    rw [Fintype.card_subtype]
    change (Finset.univ.filter
        (fun m : Fin 32768 => loc6MaskTriangleFree m.val = true)).card = _
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.isLt, hp⟩
    · intro x hx y hy heq
      exact Fin.ext heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hylt, hp⟩
      refine ⟨⟨y, Finset.mem_range.mp hylt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact hp
  calc
    _ = Fintype.card Loc6TFMask := hsub.symm
    _ = ∑ b : Fin 32, Fintype.card (Loc6TFFiber b) := by
      calc
        _ = Fintype.card Loc6TFBlocks := Fintype.card_congr loc6MaskBlockTriangleFreeEquiv
        _ = _ := Fintype.card_sigma
    _ = ∑ b : Fin 32,
        ((Finset.range 1024).filter
          (fun t => loc6MaskTriangleFree (b.val * 1024 + t) = true)).card := by
      apply Finset.sum_congr rfl
      intro b hb
      exact loc6_trianglefree_mask_fiber_count b
    _ = ∑ b : Fin 32, loc6TriangleFreeMaskBlockCounts[b.val]! := by
      apply Finset.sum_congr rfl
      intro b hb
      exact loc6_trianglefree_mask_count_block b
    _ = 5789 := by decide

theorem loc6_edge_index_symmetric (i j : Loc6Vertex) :
    loc6EdgeIndex i j = loc6EdgeIndex j i := by
  fin_cases i <;> fin_cases j <;> decide

theorem loc6_edge_index_lt_15 (i j : Loc6Vertex) (hne : i ≠ j) :
    loc6EdgeIndex i j < 15 := by
  fin_cases i <;> fin_cases j <;> simp_all [loc6EdgeIndex] <;> decide

theorem loc6_mask_adjacency_symmetric (m : Nat) (i j : Loc6Vertex) :
    loc6MaskAdj m i j = loc6MaskAdj m j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · simp [loc6MaskAdj, hij, Ne.symm hij, loc6_edge_index_symmetric]

/-- The selected unordered edges of a Boolean adjacency relation. -/
def loc6AdjEdgePairs (adj : Loc6Vertex → Loc6Vertex → Bool) :
    Finset (Loc6Vertex × Loc6Vertex) :=
  (Finset.univ.product Finset.univ).filter
    (fun e => e.1.val < e.2.val ∧ adj e.1 e.2 = true)

/-- The edge index is injective on ordered pairs with increasing endpoints. -/
theorem loc6_edge_index_inj_upper {e f : Loc6Vertex × Loc6Vertex}
    (he : e.1.val < e.2.val) (hf : f.1.val < f.2.val)
    (h : loc6EdgeIndex e.1 e.2 = loc6EdgeIndex f.1 f.2) : e = f := by
  rcases e with ⟨i,j⟩
  rcases f with ⟨i',j'⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    simp_all [loc6EdgeIndex] <;> omega

/-- The mask encoder sums one distinct power of two for each present edge. -/
theorem loc6_mask_from_adj_edge_sum (adj : Loc6Vertex → Loc6Vertex → Bool) :
    loc6MaskFromAdj adj =
      ∑ e ∈ loc6AdjEdgePairs adj, 2 ^ loc6EdgeIndex e.1 e.2 := by
  simp only [loc6MaskFromAdj]
  rw [← Finset.sum_product']
  simp [loc6AdjEdgePairs, Finset.sum_filter]

/-- Reindexing the edge sum by its unique 15-bit edge coordinates. -/
theorem loc6_mask_from_adj_edge_index_sum (adj : Loc6Vertex → Loc6Vertex → Bool) :
    loc6MaskFromAdj adj =
      ∑ k ∈ (loc6AdjEdgePairs adj).image (fun e => loc6EdgeIndex e.1 e.2), 2 ^ k := by
  rw [loc6_mask_from_adj_edge_sum]
  have hinj : Set.InjOn (fun e : Loc6Vertex × Loc6Vertex => loc6EdgeIndex e.1 e.2)
      (loc6AdjEdgePairs adj) := by
    intro e he f hf h
    exact loc6_edge_index_inj_upper
      (Finset.mem_filter.mp he |>.2.1)
      (Finset.mem_filter.mp hf |>.2.1) h
  rw [← Finset.sum_image hinj]

/-- Reading the mask bit for an increasing pair recovers its adjacency value. -/
theorem loc6_mask_from_adj_testBit (adj : Loc6Vertex → Loc6Vertex → Bool)
    (i j : Loc6Vertex) (hij : i.val < j.val) :
    (loc6MaskFromAdj adj).testBit (loc6EdgeIndex i j) = adj i j := by
  have himage : loc6EdgeIndex i j ∈
      (loc6AdjEdgePairs adj).image (fun e => loc6EdgeIndex e.1 e.2) ↔ adj i j = true := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨e, he, hidx⟩
      have heeq : e = (i,j) := loc6_edge_index_inj_upper
        (Finset.mem_filter.mp he |>.2.1) hij hidx
      subst e
      exact (Finset.mem_filter.mp he).2.2
    · intro h
      refine ⟨(i,j), ?_, rfl⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      exact ⟨hij, h⟩
  have hbits : (loc6MaskFromAdj adj).bitIndices.toFinset =
      (loc6AdjEdgePairs adj).image (fun e => loc6EdgeIndex e.1 e.2) := by
    rw [loc6_mask_from_adj_edge_index_sum]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  have hbit : (loc6MaskFromAdj adj).testBit (loc6EdgeIndex i j) = true ↔
      loc6EdgeIndex i j ∈ (loc6MaskFromAdj adj).bitIndices.toFinset := by
    rw [List.mem_toFinset]
    exact (Nat.mem_bitIndices).symm
  have hbool : (loc6MaskFromAdj adj).testBit (loc6EdgeIndex i j) = true ↔
      adj i j = true := by
    rw [hbit, hbits, himage]
  cases hb : (loc6MaskFromAdj adj).testBit (loc6EdgeIndex i j) <;>
    cases ha : adj i j <;> simp_all

/-- Encoding and decoding are inverse on every simple six-vertex adjacency
relation; this is independent of the finite list of stored roots. -/
theorem loc6_mask_from_adj_roundtrip (adj : Loc6Vertex → Loc6Vertex → Bool)
    (hsym : ∀ i j, adj i j = adj j i)
    (hdiag : ∀ i, adj i i = false) :
    ∀ i j, loc6MaskAdj (loc6MaskFromAdj adj) i j = adj i j := by
  intro i j
  by_cases heq : i = j
  · subst j
    simp [loc6MaskAdj, hdiag]
  · by_cases hlt : i.val < j.val
    · have hne : i ≠ j := heq
      simp [loc6MaskAdj, hne, loc6_mask_from_adj_testBit adj i j hlt]
    · have hval : i.val ≠ j.val := by intro h; exact heq (Fin.ext h)
      have hgt : j.val < i.val := by omega
      rw [loc6_mask_adjacency_symmetric]
      simp [loc6MaskAdj, Ne.symm heq,
        loc6_mask_from_adj_testBit adj j i hgt, hsym j i]

/-- The 15-bit encoding recovers every adjacency entry of each stored root. -/
theorem loc6_root_mask_decodes_adjacency (r : Loc6RootId) :
    ∀ i j, loc6MaskAdj (loc6RootMask r) i j = loc6RootAdj r i j := by
  intro i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> decide

theorem loc6_empty_root_automorphism_count :
    loc6RootAutomorphismCount 0 = 720 := by
  decide

/-- Exact automorphism counts for the 38 stored K6 representatives. -/
def loc6RootAutCountTable : List Nat :=
  [720, 48, 12, 12, 24, 120, 16, 4, 4, 2, 12, 6, 16, 2, 8, 2, 2, 4,
   8, 12, 4, 6, 48, 48, 4, 2, 2, 2, 10, 2, 16, 2, 4, 4, 12, 4, 8, 72]

theorem loc6_root_aut_count_table_length :
    loc6RootAutCountTable.length = 38 := by
  decide

set_option maxHeartbeats 0 in
theorem loc6_root_automorphism_counts_match_table (r : Loc6RootId) :
    loc6RootAutomorphismCount r = loc6RootAutCountTable[r.val]! := by
  fin_cases r <;> decide +kernel

/-- The orbit-size candidates from orbit-stabilizer sum to the full labeled
triangle-free mask count. The orbit-stabilizer and coverage links are separate
theorems and are not asserted here. -/
theorem loc6_root_orbit_size_candidate_sum :
    (∑ r : Loc6RootId, 720 / loc6RootAutCountTable[r.val]!) = 5789 := by
  decide

end Erdos23
