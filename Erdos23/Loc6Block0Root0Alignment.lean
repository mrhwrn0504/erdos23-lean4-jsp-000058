import Erdos23.Loc6FourEmptyRoot
import Erdos23.Loc6StoredBlock0Counts

namespace Erdos23

theorem loc6_shared_block0_root0_counts_match :
    loc6FourEmptyRootCountTable[0]! = loc6SharedBlock0CountsByRootId[0]! := by
  decide +kernel

end Erdos23
