module

public import Erdos23.CutTransfer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- The mass of the vertices in a fibre of a five-cycle colouring. -/
def fiveCycleMass {V : Type*} [Fintype V] (c : V → Fin 5) (w : V → ℚ)
    (i : Fin 5) : ℚ := ∑ v, if c v = i then w v else 0

theorem fiveCycleMass_nonneg {V : Type*} [Fintype V] (c : V → Fin 5)
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (i : Fin 5) : 0 ≤ fiveCycleMass c w i := by
  unfold fiveCycleMass
  exact Finset.sum_nonneg fun v _ => by split <;> simp_all

theorem fiveCycleMass_sum {V : Type*} [Fintype V] (c : V → Fin 5)
    (w : V → ℚ) : (∑ i : Fin 5, fiveCycleMass c w i) = ∑ v, w v := by
  classical
  unfold fiveCycleMass
  rw [Finset.sum_comm]
  simp

/-- The least expensive adjacent pair of fibres has product at most the
square of one fifth of the total vertex mass. -/
theorem exists_small_fiveCycleMass_pair {V : Type*} [Fintype V]
    (c : V → Fin 5) (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) :
    ∃ j : Fin 5, fiveCycleMass c w j * fiveCycleMass c w (j - 1) ≤
      ((∑ v, w v) / 5)^2 := by
  let n := fiveCycleMass c w
  have hn : ∀ i, 0 ≤ n i := fiveCycleMass_nonneg c w hw
  have hsum : n 0 + n 1 + n 2 + n 3 + n 4 = ∑ v, w v := by
    have h := fiveCycleMass_sum c w
    simpa [Fin.sum_univ_succ, add_assoc, n] using h
  have h := five_cycle_small_adjacent_product (n 0) (n 1) (n 2) (n 3) (n 4)
    (hn _) (hn _) (hn _) (hn _) (hn _)
  rw [hsum] at h
  rcases h with h | h | h | h | h
  · exact ⟨1, by simpa [n, mul_comm] using h⟩
  · exact ⟨2, by simpa [n, mul_comm] using h⟩
  · exact ⟨3, by simpa [n, mul_comm] using h⟩
  · exact ⟨4, by simpa [n, mul_comm] using h⟩
  · exact ⟨0, by simpa [n, show (0 : Fin 5) - 1 = 4 by decide, mul_comm] using h⟩

/-- Directed monochromatic edge mass for a two-colouring. -/
@[expose] def directedMonoMass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℚ) (side : V → Bool) : ℚ :=
  ∑ u, ∑ v, if G.Adj u v ∧ side u = side v then w u * w v else 0

theorem directedMonoMass_fiveCycle_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u)
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) (j : Fin 5) :
    directedMonoMass G w (fun v => fiveCycleCut j (c v)) ≤
      2 * (fiveCycleMass c w j * fiveCycleMass c w (j - 1)) := by
  classical
  let a := fun v => if c v = j then w v else 0
  let b := fun v => if c v = j - 1 then w v else 0
  have hp : ∀ u v, (if G.Adj u v ∧ fiveCycleCut j (c u) = fiveCycleCut j (c v)
      then w u * w v else 0) ≤ a u * b v + b u * a v := by
    intro u v
    have ha : ∀ x, 0 ≤ a x := fun x => by dsimp [a]; split <;> simp_all
    have hb : ∀ x, 0 ≤ b x := fun x => by dsimp [b]; split <;> simp_all
    by_cases h : G.Adj u v ∧ fiveCycleCut j (c u) = fiveCycleCut j (c v)
    · rcases fiveCycle_uncut_colors j _ _ (hadj u v h.1) h.2 with h' | h'
      · simp only [h, true_and, ite_true]
        have hab : a u * b v = w u * w v := by simp [a, b, h'.1, h'.2]
        linarith [mul_nonneg (hb u) (ha v)]
      · simp only [h, true_and, ite_true]
        have hab : b u * a v = w u * w v := by simp [a, b, h'.1, h'.2]
        linarith [mul_nonneg (ha u) (hb v)]
    · simp only [h, ite_false]
      exact add_nonneg (mul_nonneg (ha u) (hb v)) (mul_nonneg (hb u) (ha v))
  have hs := Finset.sum_le_sum fun u (_ : u ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) => hp u v
  change directedMonoMass G w _ ≤ _ at hs
  have he : (∑ u, ∑ v, (a u * b v + b u * a v)) =
      2 * (fiveCycleMass c w j * fiveCycleMass c w (j - 1)) := by
    change (∑ u, ∑ v, (a u * b v + b u * a v)) = 2 * ((∑ u, a u) * (∑ u, b u))
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he] at hs
  exact hs

/-- Product-weighted five-cycle bound, stated in directed edge units. -/
theorem exists_weighted_fiveCycle_cut {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Fin 5)
    (hadj : ∀ u v, G.Adj u v → c u + 1 = c v ∨ c v + 1 = c u)
    (w : V → ℚ) (hw : ∀ v, 0 ≤ w v) :
    ∃ side : V → Bool, directedMonoMass G w side ≤ 2 * ((∑ v, w v) / 5)^2 := by
  obtain ⟨j, hj⟩ := exists_small_fiveCycleMass_pair c w hw
  exact ⟨_, (directedMonoMass_fiveCycle_le G c hadj w hw j).trans
    (mul_le_mul_of_nonneg_left hj (by norm_num))⟩

/-- Every two-colouring of the five-cycle misses a consecutive pair. -/
theorem fiveCycle_has_uncut_pair (side : Fin 5 → Bool) :
    ∃ i : Fin 5, side i = side (i + 1) := by
  have h : ∀ c : Fin 5 → Bool, ∃ i : Fin 5, c i = c (i + 1) := by decide +kernel
  exact h side

/-- With unit masses on the five-cycle the weighted upper bound is sharp.
The sum counts both orientations of each cycle edge. -/
theorem fiveCycle_unit_mass_lower (side : Fin 5 → Bool) :
    (2 : ℚ) ≤ ∑ i : Fin 5, if side i = side (i + 1) then 2 else 0 := by
  obtain ⟨i, hi⟩ := fiveCycle_has_uncut_pair side
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun j : Fin 5 => if side j = side (j + 1) then (2 : ℚ) else 0)
    (fun j _ => by split <;> norm_num) (Finset.mem_univ i)
  simpa [hi] using h

end Erdos23



