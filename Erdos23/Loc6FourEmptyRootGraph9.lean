import Erdos23.Loc6FourEmptyRoot

namespace Erdos23

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Exact 16-by-16 replay of the rooted-flag matrix for root 9. -/
theorem loc6_four_empty_root_graph9_matrix_exact :
    ∀ i j : Fin 16,
      loc6FourEmptyRootEntryCount ⟨9, by decide⟩ i j =
        loc6FourEmptyRootCountTable[9]![i.val]![j.val]! := by
  decide +kernel +revert

end Erdos23
