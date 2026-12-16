import Erdos23.LevelCut

namespace Erdos23

/-- The eight unit-Lipschitz constraints around a cycle of length eight
cannot simultaneously separate both pairs of opposite vertices by four
height units. In graph language, both demanded pairs have cycle distance 4.
This blocks the direct inference from pairwise graph distance to one global
integer level function. -/
theorem cycle8_no_scalar_levels_for_both_opposite_pairs
    (a b c d e f g h : ℕ)
    (hab : a ≤ b + 1 ∧ b ≤ a + 1)
    (hbc : b ≤ c + 1 ∧ c ≤ b + 1)
    (hcd : c ≤ d + 1 ∧ d ≤ c + 1)
    (hde : d ≤ e + 1 ∧ e ≤ d + 1)
    (hef : e ≤ f + 1 ∧ f ≤ e + 1)
    (hfg : f ≤ g + 1 ∧ g ≤ f + 1)
    (hgh : g ≤ h + 1 ∧ h ≤ g + 1)
    (hha : h ≤ a + 1 ∧ a ≤ h + 1)
    (h04 : a + 4 ≤ e ∨ e + 4 ≤ a)
    (h26 : c + 4 ≤ g ∨ g + 4 ≤ c) : False := by
  rcases h04 with h04 | h40 <;>
    rcases h26 with h26 | h62 <;> omega

end Erdos23
