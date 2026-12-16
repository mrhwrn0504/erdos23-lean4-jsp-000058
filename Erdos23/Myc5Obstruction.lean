module

public import Erdos23.CutTransfer
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Tactic.FinCases

public section

namespace Erdos23

/-- The Mycielski construction on the five-cycle, with one apex. -/
abbrev Myc5Vertex := Fin 5 ⊕ (Fin 5 ⊕ Unit)

def myc5Adj : Myc5Vertex → Myc5Vertex → Prop
  | .inl i, .inl j => i + 1 = j ∨ j + 1 = i
  | .inl i, .inr (.inl j) => i + 1 = j ∨ j + 1 = i
  | .inr (.inl i), .inl j => i + 1 = j ∨ j + 1 = i
  | .inr (.inl _), .inr (.inr _) => True
  | .inr (.inr _), .inr (.inl _) => True
  | _, _ => False

instance : DecidableRel myc5Adj := fun u v => by
  rcases u with i | (i | u) <;> rcases v with j | (j | v)
  · exact inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))
  · exact inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))
  · exact isFalse (by simp [myc5Adj])
  · exact inferInstanceAs (Decidable (i + 1 = j ∨ j + 1 = i))
  · exact isFalse (by simp [myc5Adj])
  · exact isTrue (by simp [myc5Adj])
  · exact isFalse (by simp [myc5Adj])
  · exact isTrue (by simp [myc5Adj])
  · exact isFalse (by simp [myc5Adj])

def myc5Graph : SimpleGraph Myc5Vertex where
  Adj := myc5Adj
  symm.symm := by
    intro u v
    rcases u with i | (i | u) <;> rcases v with j | (j | v) <;>
      simp [myc5Adj, or_comm]
  loopless.irrefl := by
    intro u
    rcases u with i | (i | u)
    · change ¬ (i + 1 = i ∨ i + 1 = i)
      fin_cases i <;> decide
    · simp [myc5Adj]
    · simp [myc5Adj]

instance : DecidableRel myc5Graph.Adj := inferInstanceAs (DecidableRel myc5Adj)

theorem myc5_triangle_free :
    ∀ u v w, myc5Graph.Adj u v → myc5Graph.Adj v w → myc5Graph.Adj w u → False := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem myc5_color_obstruction :
    ¬ ∃ (a : Fin 5 → Fin 3) (z : Fin 3),
      (∀ i, a i ≠ a (i + 1)) ∧
      (∀ i, ∃ b : Fin 3, b ≠ z ∧ b ≠ a (i - 1) ∧ b ≠ a (i + 1)) := by
  decide

theorem myc5_no_three_coloring :
    ¬ ∃ c : Myc5Vertex → Fin 3, ∀ u v, myc5Graph.Adj u v → c u ≠ c v := by
  rintro ⟨c, hc⟩
  apply myc5_color_obstruction
  refine ⟨fun i => c (.inl i), c (.inr (.inr ())), ?_, ?_⟩
  · intro i
    exact hc _ _ (Or.inl rfl)
  · intro i
    refine ⟨c (.inr (.inl i)), hc _ _ True.intro, ?_, ?_⟩
    · apply hc
      change i + 1 = i - 1 ∨ (i - 1) + 1 = i
      exact Or.inr (sub_add_cancel i 1)
    · apply hc
      exact Or.inl rfl

def fiveCycleThreeColor (i : Fin 5) : Fin 3 := ![0, 1, 0, 1, 2] i

theorem fiveCycleThreeColor_proper :
    ∀ i j : Fin 5, (i + 1 = j ∨ j + 1 = i) →
      fiveCycleThreeColor i ≠ fiveCycleThreeColor j := by decide

/-- The five-cycle homomorphism route does not cover all triangle-free graphs. -/
theorem myc5_no_five_cycle_map :
    ¬ ∃ c : Myc5Vertex → Fin 5, ∀ u v, myc5Graph.Adj u v →
      c u + 1 = c v ∨ c v + 1 = c u := by
  rintro ⟨c, hc⟩
  apply myc5_no_three_coloring
  exact ⟨fiveCycleThreeColor ∘ c, fun u v huv => fiveCycleThreeColor_proper _ _ (hc u v huv)⟩

/-- An explicit cut of the obstruction graph, leaving four edges uncut. -/
def myc5Side : Myc5Vertex → Bool
  | .inl i => (![false, false, true, false, true] : Fin 5 → Bool) i
  | .inr (.inl i) => (![true, true, true, false, true] : Fin 5 → Bool) i
  | .inr (.inr _) => false

theorem myc5_uncut_directed_count :
    uncutCount (directedEdges myc5Graph) myc5Side = 8 := by
  have he : directedEdges myc5Graph = Finset.univ.filter
      (fun p : Myc5Vertex × Myc5Vertex => myc5Graph.Adj p.1 p.2) := by
    ext p
    simp [mem_directedEdges_iff]
  rw [he]
  unfold uncutCount
  decide

theorem myc5_uncut_count : (uncutSubgraph myc5Graph myc5Side).edgeFinset.card = 4 := by
  have h := directed_uncut_count_eq_two_mul_undirected myc5Graph myc5Side
  rw [myc5_uncut_directed_count] at h
  omega

end Erdos23

