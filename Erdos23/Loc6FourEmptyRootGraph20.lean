import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exact 16-by-16 replay of the rooted-flag matrix for root 20. -/
theorem loc6_four_empty_root_graph20_matrix_exact :
    ∀ i j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨20, by decide⟩ i j =
        loc6FourEmptyRootCountTable[20]![i.val]![j.val]! := by
  decide +kernel +revert

end Erdos23
