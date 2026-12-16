import Erdos23.Horn

public section

namespace Erdos23

variable {V : Type*}

/-- Evaluate the package's five-cycle Horn form after assigning the five
cycle positions to vertices of a larger root set. The order is explicit:
position `i` receives the coordinate at `cycle i`. -/
noncomputable def hornEmbeddedQuadratic (cycle : Fin 5 → V) (x : V → ℚ) : ℚ :=
  hornCycleQuadratic (fun i => x (cycle i))

/-- Embedding the five cycle positions into any root set preserves the exact
Horn quadratic form, with the package's ordered cycle convention. -/
theorem horn_embedded_quadratic_agrees (cycle : Fin 5 → V) (x : V → ℚ) :
    hornEmbeddedQuadratic cycle x =
      hornForm (x (cycle 0)) (x (cycle 1)) (x (cycle 2))
        (x (cycle 3)) (x (cycle 4)) := by
  exact horn_cycle_matrix_agrees (fun i => x (cycle i))

/-- Every package-style embedding/permutation of the five-cycle Horn matrix
remains copositive on nonnegative root coordinates. -/
theorem horn_embedded_copositive (cycle : Fin 5 → V) (x : V → ℚ)
    (hx : ∀ v, 0 ≤ x v) :
    0 ≤ hornEmbeddedQuadratic cycle x := by
  rw [horn_embedded_quadratic_agrees]
  exact horn_copositive _ _ _ _ _
    (hx (cycle 0)) (hx (cycle 1)) (hx (cycle 2)) (hx (cycle 3)) (hx (cycle 4))

end Erdos23
