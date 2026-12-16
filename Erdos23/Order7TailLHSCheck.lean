module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith

public section

namespace Erdos23

/-- Exact rational strict negativity checks on all 107 graphs in G_7 for both
order-7 tail certificates (D_2 <= 1/25 on lower tail and upper tail). -/

def o7LowerTail_Den : ℤ := 630000000000
def o7LowerTail_CutWeights : Array ℤ := #[494968, 817920, 2450557, 3, 796667, 1]
def o7LowerTail_BandLams : Array ℤ := #[2677, 17398, 10895, 335152, 102708, 645375, 14233, 6670, 171933, 1619933, 2885960, 402164, 3003168, 74023, 51328, 105884, 32093, 134146]
def o7LowerTail_LHSNums : Array ℤ := #[
  -152178390, -153286485, -152689104, -153301437,
  -152911224, -152488755, -153246870, -153527880,
  -153591063, -153551359, -153717896, -153743112,
  -153770343, -153747879, -153839694, -153426306,
  -153736399, -153401258, -153831055, -153652266,
  -153617991, -153894942, -153730197, -153744389,
  -153859656, -153152136, -153851832, -153681183,
  -153980208, -153916599, -153635454, -153735834,
  -153799590, -153533205, -153283740, -153756342,
  -153634575, -153784178, -153955675, -153778914,
  -153937431, -153858782, -153998152, -153844734,
  -153943839, -153829485, -153851158, -153978165,
  -153820041, -153681841, -153777058, -153764497,
  -154032254, -153840354, -153901585, -153966048,
  -153948176, -153789255, -153827271, -153875142,
  -153899471, -153694071, -153990942, -153982407,
  -154229613, -153788309, -153698576, -153850164,
  -153985255, -153960817, -153923362, -153957491,
  -154033245, -153651646, -154011822, -153975093,
  -153402140, -153917617, -153997828, -153824871,
  -153970454, -153952599, -153938488, -153901664,
  -153925599, -152915337, -154106124, -154154970,
  -153954795, -154161540, -153650317, -153774774,
  -153711160, -153927691, -153641880, -153807237,
  -153847674, -154050788, -153787263, -153830574,
  -153982008, -153976885, -153766288, -153860059,
  -153965485, -154113396, -154168065,
]
theorem o7LowerTail_Den_pos : 0 < o7LowerTail_Den := by decide
set_option maxRecDepth 4000 in
theorem o7LowerTail_weights_valid : o7LowerTail_CutWeights.toList.all (fun w => decide (0 ≤ w)) = true ∧ 0 < o7LowerTail_CutWeights.toList.foldl (· + ·) 0 ∧ o7LowerTail_BandLams.toList.all (fun l => decide (0 ≤ l)) = true := by decide
set_option maxRecDepth 4000 in
theorem o7LowerTail_LHS_all_neg_int : ∀ g : Fin 107, o7LowerTail_LHSNums.getD g.val 0 < 0 := by decide
theorem o7LowerTail_LHS_all_neg_rat (g : Fin 107) : ((o7LowerTail_LHSNums.getD g.val 0 : ℤ) : ℚ) / (o7LowerTail_Den : ℚ) < 0 := by
  have hnum : ((o7LowerTail_LHSNums.getD g.val 0 : ℤ) : ℚ) < 0 := by exact_mod_cast o7LowerTail_LHS_all_neg_int g
  have hden : (0 : ℚ) < (o7LowerTail_Den : ℚ) := by exact_mod_cast o7LowerTail_Den_pos
  exact (div_lt_iff₀ hden).mpr (by linarith)

def o7UpperTail_Den : ℤ := 6300000000000
def o7UpperTail_CutWeights : Array ℤ := #[24131, 4295213, 680654]
def o7UpperTail_BandLams : Array ℤ := #[9086615, 3372221, 1589993]
def o7UpperTail_LHSNums : Array ℤ := #[
  -3753428175, -3791970885, -3793084557, -3808695591,
  -3799110387, -3811215345, -3797576865, -3801847395,
  -3800452029, -3804265167, -3807269163, -3811250601,
  -3809002359, -3798830097, -3806878017, -3803270463,
  -3809849997, -3806247339, -3810015735, -3811247893,
  -3808537473, -3809273931, -3814270551, -3810934697,
  -3808918593, -3800336493, -3810504531, -3804895389,
  -3808762569, -3810347727, -3808291347, -3808913247,
  -3804429885, -3808178805, -3790211325, -3806273901,
  -3833817705, -158968196739, -233936877135, -3813179577,
  -3811758273, -3811408731, -748225517931, -3820256707,
  -3812916527, -3805417035, -3811055269, -3813512165,
  -2162527940173, -3811269573, -3811422669, -3819403311,
  -2485736838107, -3812823507, -3811858965, -3813587369,
  -3811338723, -3810150765, -3814298503, -3812202661,
  -3813931903, -3799934703, -3807151461, -3813103581,
  -3809343819, -3810869127, -3810514723, -2773424108007,
  -3813096165, -2555270830941, -3812989461, -3813651903,
  -3814400865, -3807391323, -3813376761, -3810767919,
  -3805060845, -3811168341, -3811524199, -3814167903,
  -3809591437, -3812046957, -3814422699, -3809326077,
  -3811712157, -3806033481, -3808093377, -3810236715,
  -3808761135, -3795829155, -3951162711, -3827499507,
  -1690523380845, -3814815303, -3807280245, -246584812341,
  -3808189437, -3814974099, -3907373379, -3848634837,
  -3812982099, -3812357895, -3809081499, -3812704257,
  -3808643295, -3807433353, -3813935895,
]
theorem o7UpperTail_Den_pos : 0 < o7UpperTail_Den := by decide
set_option maxRecDepth 4000 in
theorem o7UpperTail_weights_valid : o7UpperTail_CutWeights.toList.all (fun w => decide (0 ≤ w)) = true ∧ 0 < o7UpperTail_CutWeights.toList.foldl (· + ·) 0 ∧ o7UpperTail_BandLams.toList.all (fun l => decide (0 ≤ l)) = true := by decide
set_option maxRecDepth 4000 in
theorem o7UpperTail_LHS_all_neg_int : ∀ g : Fin 107, o7UpperTail_LHSNums.getD g.val 0 < 0 := by decide
theorem o7UpperTail_LHS_all_neg_rat (g : Fin 107) : ((o7UpperTail_LHSNums.getD g.val 0 : ℤ) : ℚ) / (o7UpperTail_Den : ℚ) < 0 := by
  have hnum : ((o7UpperTail_LHSNums.getD g.val 0 : ℤ) : ℚ) < 0 := by exact_mod_cast o7UpperTail_LHS_all_neg_int g
  have hden : (0 : ℚ) < (o7UpperTail_Den : ℚ) := by exact_mod_cast o7UpperTail_Den_pos
  exact (div_lt_iff₀ hden).mpr (by linarith)

end Erdos23
