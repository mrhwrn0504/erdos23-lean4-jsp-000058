import Erdos23.LevelCut

namespace Erdos23

def wagnerEdges : Finset (Fin 8 × Fin 8) :=
  {(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(0,7),(0,4),(1,5),(2,6),(3,7)}

def wagnerAdj (i j : Fin 8) : Bool :=
  decide ((i,j) ∈ wagnerEdges ∨ (j,i) ∈ wagnerEdges)

def wagnerGraph : SimpleGraph (Fin 8) :=
  SimpleGraph.mk' ⟨wagnerAdj, by decide, by decide⟩

instance : DecidableRel wagnerGraph.Adj := fun i j => by
  change Decidable (wagnerAdj i j = true)
  infer_instance

theorem wagner_triangle_free : ∀ a b c, wagnerGraph.Adj a b → wagnerGraph.Adj b c →
    wagnerGraph.Adj c a → False := by decide +kernel

private def wagnerExample : Fin 8 → Bool := fun i => (90 : Nat).testBit i.val

/-- Only one orientation of each edge is needed for the enumeration. -/
private theorem wagner_both_directions (s : Fin 8 → Bool) :
    cutCount (directedEdges wagnerGraph) s = 2 * cutCount wagnerEdges s := by
  have hed : directedEdges wagnerGraph = wagnerEdges ∪ wagnerEdges.image Prod.swap := by
    decide +kernel
  have hd : Disjoint wagnerEdges (wagnerEdges.image Prod.swap) := by decide +kernel
  have hswap : ((wagnerEdges.image Prod.swap).filter fun e => s e.1 ≠ s e.2) =
      (wagnerEdges.filter fun e => s e.1 ≠ s e.2).image Prod.swap := by
    rw [Finset.filter_image]
    simp only [Prod.fst_swap, Prod.snd_swap, ne_comm]
  rw [hed, cutCount, Finset.filter_union,
    Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hd), hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  rw [two_mul, cutCount]

private def conflict (s : Fin 8 → Bool) (i : Fin 8) : Prop :=
  s i = s (i+1) ∧ s (i+4) = s (i+5) ∧ s i ≠ s (i+4) ∧
  s (i+1) ≠ s (i+5) ∧ s (i+1) ≠ s (i+2) ∧ s (i+2) ≠ s (i+3) ∧
  s (i+3) ≠ s (i+4) ∧ s (i+5) ≠ s (i+6) ∧ s (i+6) ≠ s (i+7) ∧ s (i+7) ≠ s i

private instance (s : Fin 8 → Bool) (i : Fin 8) : Decidable (conflict s i) := by
  unfold conflict
  infer_instance

set_option maxHeartbeats 2000000 in
private theorem wagner_enumeration : ∀ s : Fin 8 → Bool,
    cutCount wagnerEdges s ≤ 10 ∧
    (10 ≤ cutCount wagnerEdges s → ∃ i : Fin 8, conflict s i) := by
  decide +kernel

theorem wagner_maximum_cut :
    cutCount (directedEdges wagnerGraph) wagnerExample = 20 ∧
    ∀ s, cutCount (directedEdges wagnerGraph) s ≤ cutCount (directedEdges wagnerGraph) wagnerExample := by
  have h : cutCount (directedEdges wagnerGraph) wagnerExample = 20 := by
    rw [wagner_both_directions]
    decide
  refine ⟨h, fun s => ?_⟩
  rw [h,wagner_both_directions]
  exact Nat.mul_le_mul_left 2 (wagner_enumeration s).1

private theorem wagner_edges_at : ∀ i : Fin 8,
    wagnerGraph.Adj i (i+1) ∧ wagnerGraph.Adj (i+4) (i+5) ∧
    wagnerGraph.Adj i (i+4) ∧ wagnerGraph.Adj (i+1) (i+5) ∧
    wagnerGraph.Adj (i+1) (i+2) ∧ wagnerGraph.Adj (i+2) (i+3) ∧
    wagnerGraph.Adj (i+3) (i+4) ∧ wagnerGraph.Adj (i+5) (i+6) ∧
    wagnerGraph.Adj (i+6) (i+7) ∧ wagnerGraph.Adj (i+7) i := by decide +kernel

theorem wagner_no_common_levels (s : Fin 8 → Bool)
    (hMax : ∀ t, cutCount (directedEdges wagnerGraph) t ≤ cutCount (directedEdges wagnerGraph) s)
    (L : Fin 8 → ℕ)
    (hshort : ∀ u v, wagnerGraph.Adj u v → s u ≠ s v → nearLevels L u v)
    (hlong : ∀ u v, wagnerGraph.Adj u v → s u = s v → levelFar L (u,v)) : False := by
  have hh := hMax wagnerExample
  rw [wagner_maximum_cut.1, wagner_both_directions] at hh
  obtain ⟨i, h⟩ := (wagner_enumeration s).2 (by omega)
  obtain ⟨a,b,c,d,e,f,g,j,k,l⟩ := h
  obtain ⟨a',b',c',d',e',f',g',j',k',l'⟩ := wagner_edges_at i
  have ha := hlong _ _ a' a
  have hb := hlong _ _ b' b
  have hc := hshort _ _ c' c
  have hd := hshort _ _ d' d
  have he := hshort _ _ e' e
  have hf := hshort _ _ f' f
  have hg := hshort _ _ g' g
  have hj := hshort _ _ j' j
  have hk := hshort _ _ k' k
  have hl := hshort _ _ l' l
  simp only [levelFar,nearLevels] at ha hb hc hd he hf hg hj hk hl
  omega

end Erdos23
