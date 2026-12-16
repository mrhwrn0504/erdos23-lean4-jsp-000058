# Formalization audit of the recovered JSP-000058 package

## Earlier dual-only finite LP-Q certificate verification (2026-12-14)

This records the completed dual-only source version. The later graph-semantics
formalization below has regenerated these sources and supersedes the build
status here; use the live replay checkpoint in `FORMALIZATION_STATUS.md` for
the current verification state.

The exact certificate data are now checked inside Lean for all 72 Graph Atlas
instances and all 4,944 K8/order-nine/order-ten instances. The sparse-certificate
generator is
`workspace/erdos23_run/audit/generate_lpq_sparse_lean_certificates.py`; it
locks the three input JSON files by SHA-256. The Lean checker reconstructs
cut capacities from the exported edge lists and checks multiplier indices,
nonnegativity, every demand-cover inequality, the exact dual objective, and
the `n²` target. All 104 sparse Lean modules compile. Their 4,944
`#print axioms` records use only standard Lean dependencies; the independent
audit is `workspace/erdos23_run/audit/verify_lpq_sparse_lean_axiom_audit.py`.

The independent exact Python checkers were rerun: 72 Graph Atlas graphs,
182 K8 graphs, 730 connected bipartite order-nine graphs, and 4,032 connected
bipartite order-ten graphs all have verified exact dual inequalities and
objectives. The Lean certificate checks currently take the edge and eligible
demand/weight lists as data; graph-catalog completeness, pickle decoding, and
the proof that each demand list is exactly the eligible distance-pair set
remain outside Lean. These finite LP-Q certificates also do not certify the
separate original flag-algebra density-band optimizer, whose final exact
certificate and solver log are absent.

## Result

The Lean project now checks the package's main general lemmas relevant to the
proof strategy, including localized rows, moment averaging, Horn copositivity,
cut probabilities, the finite expectation-to-existence step, the Γ-to-count
implication, and the exact `umat` entry semantics. The current root file has
714 `#print axioms` declarations; this is a declaration count, not a count of
package claims fully verified. Separate exact replayers
verify selected finite data, including the K8 `Aa`/`Ae`/`Mem` tables; they do
**not** verify the package's numerical optimization or the Erdős #23 conclusion.
The recovered package is a floating-point flag-algebra/LP/SDP search, and it
contains no final solver log or exact rational certificate. The separate
Lean project now proves a conditional reduction from the stated LP-Q bound
to the theorem, but neither the package nor the formalization proves that
universal LP-Q bound or validates it from an exact solver certificate.

The [2026-12-12 proof record](MULTI_ANGLE_2026-12-12.md) adds the unique
six-vertex root classification, conditional deletion results for levels and
branch cuts, and a weighted load theorem for trees of diameter at most five.
The radial modules handle two consecutive endpoint depths of arbitrary
size across a common center, provided the endpoints of each pair are at
equal depth. The abstract load proofs are in Lean. The construction from
the central edge of an arbitrary diameter-five tree is given on paper.
The order-ten partition certificates have an independent integer checker.
They are separate from the package's missing density-band certificates.

## Scope and unavailable submitted manuscript

The original user-supplied files `C:\Users\Administrator\Desktop\凌\erdos23_lp.tex`
and `erdos23_lp.pdf` are not present at that desktop path or anywhere in the
recovered workspace under those filenames. The audit below therefore covers
the recovered source package and the current Lean project, but it does not
claim a line-by-line verification of those two submitted manuscript files.
Any manuscript-specific assertions not reproduced in the recovered package
remain outside the verified scope until those files are restored.

## Lean-checked statements

1. `Erdos23.product_pair_bound`: pointwise bounds `q ≤ f i * g i`, together
   with equal total products, imply `q ^ card(ι) ≤ (∏ i, f i) ^ 2`.
2. `Erdos23.finite_weighted_row_certificate_sound`: on a finite atom set, if
   nonnegative rational weights combine score rows to at most `-δ` at every
   atom, with `δ > 0`, then every probability distribution has negative
   expected score on at least one row.
3. `Erdos23.negative_score_implies_ratio_bound`: a negative score
   `cutMass - 2 * threshold * rootMass`, with positive `rootMass`, implies
   `cutMass / (2 * rootMass) < threshold`.
4. `Erdos23.localized_band_scalars`: the lower, upper, and second-order
   scalar factors are nonnegative when `lo ≤ rho ≤ hi` and the event mass is
   nonnegative.
5. `Erdos23.localized_slemma_expansion`,
   `Erdos23.localized_slemma_from_disjoint_factorizations`, and
   `Erdos23.localized_slemma_from_finite_product_sampling` and
   `Erdos23.localized_slemma_from_finite_vertex_sampling`: the second-order
   expression in `fa10/localize.py` expands to `P(G)(rho-lo)(hi-rho)`. The
   finite-vertex theorem applies the exact product identity to two independent
   ordered vertex-pair samples under a shared finite vertex measure/kernel.
6. `Erdos23.localized_rows_nonneg`: the three localized scalar row formulas
   are nonnegative under those factorisations and band assumptions.
7. `Erdos23.horn_cubic_identity`: the cubic factorization of the 5-cycle
   Horn quadratic form is an exact polynomial identity.
8. `Erdos23.horn_copositive`: the 5-cycle Horn form is nonnegative on the
   nonnegative orthant; the proof checks the exact identity and nonnegative
   summands, rather than relying on a floating-point eigenvalue test.
9. `Erdos23.weighted_copositive_moment_nonneg`: nonnegative rank-one moment
   matrices average any pointwise nonnegative quadratic evaluation to a
   nonnegative matrix pairing.
10. `Erdos23.statewise_psd_cut_row_nonnegative`: a generic sufficient
    condition: if every state matrix is positive semidefinite, pairing it
    with the row-major entries of `v ⊗ v` gives a nonnegative row under every
    nonnegative state distribution. This is not the package's stated
    soundness condition. The actual `mccuts.py` comment restricts validity to
    blow-ups of vertex-minimal counterexamples, and the recovered data even
    contains a state matrix with a negative diagonal entry (see the exact
    counterexample audit below).
11. `Erdos23.horn_cycle_matrix_agrees`: the standard 5-cycle matrix with
    `-1` on cycle edges and `1` elsewhere has exactly the Horn quadratic
    form used in the copositivity proof.
12. `Erdos23.horn_embedded_quadratic_agrees` and
    `Erdos23.horn_embedded_copositive`: assigning the five ordered cycle
    positions to coordinates of an arbitrary root set preserves the exact
    Horn form and its nonnegativity. This verifies the mathematical
    permutation/embedding operation, but does not establish that the loaded
    `Aa`/`Mem` arrays or NumPy flattening in the package correspond to that
    formal map.
13. `Erdos23.finite_product_expectation_factorizes` and
    `Erdos23.finite_product_expectation_factorizes_three`: expectations factor
    across two and three independent finite coordinate blocks, exactly over
    the rationals.

The separate matrix-valued localization extension in
`Erdos23/LocalizedGram.lean` proves that independent root/edge sampling
factors each localized moment-matrix entry, and that lower/upper localized
Gram matrices are positive semidefinite when the mean edge localizer is
nonnegative. `Erdos23.localized_slemma_gram_psd` gives the two-independent-edge
matrix analogue for `(e_1-lo)(hi-e_2)`. These formalize the finite
independent-sample algebra behind `locblocks.py`. The new
`Erdos23.independent_flag_localized_pair_entry_eq_gram` and
`Erdos23.independent_flag_localized_pair_psd` additionally factor two
product-weight flag-extension coordinates into the Gram matrix of their
conditional feature means; interpreting them as probability samples requires
the corresponding normalization and nonnegativity conditions. This narrows
the remaining gap to identifying the stored `M_b(t)` arrays with these
pair-sampling formulas and formalizing the continuous graphon measure.
`Erdos23.finite_iid_tuple_weight_permutation` and
`Erdos23.finite_iid_expectation_permutation_invariant` prove exchangeability
of product-weighted finite vertex samples under coordinate permutations. For
probability semantics, the vertex weights must be nonnegative and normalized.
`Erdos23.finite_iid_split_expectation_factorizes` packages the resulting finite
expectation factorization for a sample indexed by a disjoint union. It is a
finite algebraic bridge only; the exact identity between that formula and the
stored loc8 partition counts, plus the graphon model, remains open.

The newer `Erdos23/Loc6Sampling.lean` and `Erdos23/FlagSampling.lean`
formalize an additional finite weighted model. Each six-set and its three
complement matchings forms one of 630 outcomes. For a finite triangle-free
graph with normalized nonnegative vertex weights, the three exact localized
scalar expressions have expectations equal to a nonnegative root-type mass
times `(rho-lo)^2`, `(rho-hi)^2`, or `(rho-lo)(hi-rho)`. For abstract
flag features, the expectation of the quadratic score over iid finite vertex
samples equals an average of squares. Consequently the correctly averaged
finite-model localized matrix score is nonnegative, including samples with
repeated vertices. This does not claim that an individual sampled graph's
flag-pair matrix is positive semidefinite. `Erdos23/Loc6Alignment.lean`
imports the ten block coordinate maps from the exact replayer output and
kernel-checks their lengths, injectivity, and bounds. This certifies that
each supplied map is a permutation of its block coordinates. The Lean
development does not yet prove that those particular permutations align
each serialized matrix entry with the corresponding abstract flag-pair
entry. The independent exact replayer checks that finite entrywise identity.
The ten reconstructed root rows and flag-code lists are also included in
Lean. Kernel computation verifies the root rows encode simple triangle-free
graphs, each flag has the required number and range of masks, and the stored
flags are exactly all triangle-free codes that are lexicographically
canonical under permutations of the extension vertices. This proves
completeness of the finite flag catalog for each supplied root. It does not
yet prove that each catalog code matches the corresponding coordinate of a
serialized matrix.
The continuous graphon measure and its sampling identities also remain
outside Lean.

Block 9 (empty root with 3×3 matrices) is checked entrywise inside Lean. For
each of the 38 six-vertex roots, the theorem enumerates its 20 complementary
three-vertex splits, classifies each side by its 0/1/2 edges, and proves all
nine integer matrix counts equal the included table. It also proves the
counts sum to 20 for each root. The independently checked stored coordinate
permutation for this block is the identity, and the exact replayer confirms
these counts round to the stored binary64 coefficients. Blocks 0–9 now have separate exact Lean treatments; all ten have
entrywise Lean count-table semantics.

The empty six-vertex graph's 16-by-16 matrix is checked entrywise: its only
nonzero entry is 720 at `(0,0)`. For the next six-vertex representative,
`loc6_four_empty_root_graph1_row0_exact` through
`loc6_four_empty_root_graph1_row7_exact` check the first eight matrix rows
(`i=0,…,7`, 128 cells) by kernel reduction of the exact 720-permutation sums.
The independent structural module proves that every flag mask for the
one-edge representative is zero or a singleton bit, that the two extension
masks cannot both be nonzero, and that the only nonzero cell in row 8 is
`(8,0)=48`; it also proves every cell in rows 9–15 zero. Thus all 256 cells
for this representative are verified entrywise. Its total 432 has a separate
exact check. Dedicated exact replays now verify the complete 16-by-16 matrices
for every root ID 0–22: IDs 2–5 use structural support classifications,
IDs 8–22 are checked directly by kernel reduction of the finite permutation
sums, and IDs 6–7 use symmetry and a direct replay, respectively. For IDs
23–37, absence of an independent four-set proves all 256 cells zero. Thus all
38 root-indexed 16-by-16 exact permutation-count matrices in
`Loc6FourEmptyRootCountTable` are now Lean-verified. The graph-ID to serialized
row map is now encoded in `Loc6StoredRowAlignment.lean`; Lean checks the
38-by-10 exact mass-signature match and uniqueness. The extraction of stored
matrix rows from the binary files and their conversion to exact signatures is
still validated by the independent Python replayer and file hashes, not Lean.
All ten `loc6` count blocks have Lean entrywise semantics; the `loc8` graphon identification and
data-specific PSD certificates remain open.

The loc8 replayer now checks every block's distinct stored binary64 values
using exact dyadic rationals. Across all 48 blocks, the maximum scaled error
from the reconstructed integer count is exactly
`86625/70368744177664 < 2^-28` (block 38); for the empty-root block it is
`525/4503599627370496`. This rigorous nearest-integer check validates the
stored finite count data, but it does not identify those counts with the
continuous graphon expectation in Lean.
This supplies the symmetry step needed when comparing different ordered
vertex partitions in the reconstructed `loc8`/`loc6` matrices; the concrete
partition-to-table identity is still not in Lean.
14. `Erdos23.binary_cut_probabilities_sum` and
    `Erdos23.same_side_probability_range`: same-side and different-side
    probabilities sum to one and lie in `[0,1]` for a valid input probability.
15. `Erdos23.exists_cost_le_finite_average`: some outcome of a finite
    probability distribution has cost no greater than its expectation.
16. `Erdos23.exists_cut_with_cost_le_edge_bounds`: edgewise expected uncut
    cost bounds imply the existence of a cut whose total uncut cost is at most
    the sum of those bounds.
17. `Erdos23.cardinal_le_n_sq_div_25_of_gamma_bound`: if all selected pair
    distances are at least four and their shifted-square sum is at most `N²`,
    then the number of selected pairs is at most `N² / 25`.
18. `Erdos23.assignment_same_side_entry_range` and
    `Erdos23.assignment_same_side_deterministic`: the `umat` entry in
    `fa/solve_fa.py` is a valid same-side probability for fractional labels
    and the same-side indicator for binary labels.
19. `Erdos23.independent_binary_pair_weights_sum` and
    `Erdos23.independent_binary_pair_same_side_expectation`: the four-outcome
    independent binary model is normalized, and its expected same-side
    indicator equals the `umat` formula.
20. `Erdos23.independent_binary_pair_weight_nonneg`: each of the four outcome
    weights is nonnegative for valid Bernoulli parameters, completing the
    finite probability-distribution checks.
21. `Erdos23.integral_bound_rounds_down` and
    `Erdos23.blowup_error_rounds_down`: an integer bound with strict additive
    error below one rounds down to the target integer.
22. `Erdos23.deletion_lift_preserves_total_mass`: any deletion/lift matrix
    whose source columns sum to one preserves total probability mass.
23. `Erdos23.k8_aggregate_mass_eq_one`: if unnormalized `Aa` counts sum to
    90 across K8 root types for every graph state, the package's normalized
    aggregate K8 mass is one.
24. `Erdos23.normalized_block_mass_eq_one`: finite rational block counts
    whose total equals their nonzero denominator have normalized aggregate
    mass one.
25. `Erdos23.crossingWalk_same_side_iff_even`: the endpoints of a walk made
    entirely of cut edges lie on the same side exactly when its length is even.
26. `Erdos23.trianglefree_edge_no_common_neighbor`: the endpoints of an edge
    in a triangle-free graph have no common neighbor.
27. `Erdos23.even_positive_ne_two_ge_four`: every positive even natural number
    other than two is at least four.
28. `Erdos23.cutCount_strict_after_boundary_flip`: flipping a set strictly
    improves the finite cut when its nonempty boundary consists of uncut edges.
29. `Erdos23.crossingWalk_snoc`: a crossing edge can be appended to a crossing
    walk.
30. `Erdos23.maximum_cut_uncut_edge_preserves_crossing_reachability`: in a
    finite maximum cut, an uncut edge cannot leave the cut-edge-reachable set.
31. `Erdos23.trianglefree_uncut_crossing_walk_length_ge_four`: every crossing
    walk between the endpoints of a triangle-free uncut edge has length at
    least four.
32. `Erdos23.maximum_cut_trianglefree_uncut_edge_has_long_crossing_walk`:
    combines reachability and the length lower bound for every such walk.
33. `Erdos23.cut_uncut_count_sum` and
    `Erdos23.maximum_cut_minimizes_uncut_count`: cut and uncut edges partition
    the edge list, and a maximum cut minimizes the uncut count.
34. `Erdos23.directed_cut_count_eq_two_mul_undirected` and
    `Erdos23.directed_uncut_count_eq_two_mul_undirected`: directed pair counts
    are exactly twice their undirected `SimpleGraph` edge counts.
35. `Erdos23.exists_maximum_cut`: every finite simple graph has a maximum cut.
36. `Erdos23.maximum_cut_minimizes_undirected_uncut_edge_count`: a maximum
    cut minimizes the actual undirected number of uncut edges.
    `Erdos23.maximum_cut_uncut_card_le_iff_bipartizing_deletion_bound` gives
    the direct equivalence between a bound on that count and a bipartizing
    deletion set with the same real bound.
37. `Erdos23.uncut_edge_card_le_n_sq_div_25_of_gamma_bound`: the Γ-to-count
    implication specialized to a finite simple graph's uncut-edge subgraph.
38. `Erdos23.delete_uncutSubgraph_eq_cutSubgraph` and
    `Erdos23.cutSubgraph_isBipartite`: deleting all uncut edges leaves exactly
    the crossing subgraph, which is bipartite.
39. `Erdos23.exists_bipartizing_deletion_of_gamma_bound`: the complete
    conditional implication from the graph's Γ bound to an explicit
    bipartizing deletion set of size at most `N²/25`.
40. `Erdos23.walk_length_exists` and
    `Erdos23.exists_walk_attaining_shortestWalkLength`: connected vertex pairs
    have a well-defined, attained shortest-walk length.
41. `Erdos23.cutSubgraph_walk_length_ge_four`: every walk in the cut subgraph
    between the endpoints of a triangle-free uncut edge has length at least
    four.
42. `Erdos23.maximum_cut_uncut_edge_connected_in_cutSubgraph` and
    `Erdos23.maximum_cut_uncut_edge_shortestWalkLength_ge_four`: the abstract
    connectivity argument transfers to the actual simple-graph cut subgraph,
    and its shortest-path distance is at least four.
43. `Erdos23.maximum_cut_cutSubgraphDistance_ge_four`: the shortest-path
    distance is defined on undirected vertex pairs and is at least four on
    every uncut edge of a triangle-free maximum cut.
44. `Erdos23.exists_bipartizing_deletion_of_cutSubgraphGamma_bound`: a bound
    on the Γ sum using those actual graph distances implies the original
    `N²/25` edge-deletion conclusion.
45. `Erdos23.exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion`:
    any bipartizing edge deletion set contains all edges left uncut by some
    coloring of the original graph.
46. `Erdos23.maximum_cut_uncut_count_le_bipartizing_deletion_card`: every
    bipartizing deletion set is at least as large as the maximum-cut uncut
    edge set.
47. `Erdos23.exists_minimum_bipartizing_deletion_of_maximum_cut`: the
    maximum-cut uncut edges attain the minimum possible deletion cardinality.
48. `Erdos23.cutCount_boundary_partition`: splitting a cut by a vertex-set
    boundary partitions its cut-edge count into boundary and interior terms.
49. `Erdos23.cutCount_boundary_flip_eq_uncut`: flipping the set exchanges cut
    and uncut status on each boundary edge.
50. `Erdos23.cutCount_internal_flip_eq`: the same flip preserves cut status
    on edges not crossing that boundary.
51. `Erdos23.maximum_cut_uncut_boundary_le_cut_boundary`: for every vertex
    set, uncut edges crossing its boundary are bounded by cut edges crossing
    it; this is the directed-edge LP-Q cut constraint for the actual demand
    vector supported on uncut graph edges.
52. `Erdos23.directed_uncut_boundary_count_eq_two_mul_undirected` and
    `Erdos23.directed_cut_boundary_count_eq_two_mul_undirected`: both sides of
    the constraint convert exactly from oriented to undirected graph counts.
53. `Erdos23.maximum_cut_undirected_boundary_constraint`: the actual
    `SimpleGraph` uncut-edge demand vector satisfies every LP-Q cut constraint
    in the usual undirected convention.
54. `Erdos23.eligible_indicator_weighted_objective_eq_sum`: the LP-Q
    weighted objective of an indicator supported on eligible pairs is exactly
    the weight sum over its support, identifying the graph's uncut-edge
    demand objective with Γ.
55. `Erdos23.lpq_indicator_feasible_of_cut_bounds`: a zero-one demand vector
    is LP-Q feasible when it is supported on eligible pairs and meets every
    cut capacity.
56. `Erdos23.lpq_exact_dual_certificate_sound`: a nonnegative rational dual
    certificate with cut-cover and unit-bound multipliers bounds every
    feasible rational LP-Q objective by its exact dual value.
    `Erdos23.lpq_real_dual_certificate_sound` proves the real-valued analogue,
    while `Erdos23.lpq_rational_dual_certificate_sound_for_real_primal` shows
    that rational certificate data bound every real feasible primal vector.
57. `Erdos23.lpq_universal_bound_controls_selected_weight`: a universal
    objective bound over feasible vectors bounds the weighted sum of any such
    selected demand set.
58. `Erdos23.lpq_extend_feasible_by_zero`: a feasible demand on a subset of
    eligible pairs extends by zero to the full candidate set.
59. `Erdos23.uncutBoundary_edgeFinset_eq_filter`: identifies the uncut graph
    edges crossing a vertex-set boundary with the filtered unordered-edge set.
60. `Erdos23.maximum_cut_uncut_indicator_lpq_feasible`: verifies the
    maximum-cut uncut-edge indicator is feasible on all same-side pairs at
    cut-subgraph distance at least four.
61. `Erdos23.exists_bipartizing_deletion_of_lpq_bound`: reduces the universal
    LP-Q objective bound on those pairs to the original Erdős #23 conclusion.

The first statement is an algebraic sublemma. The second is an abstract finite
certificate soundness lemma. None supplies the package-specific rows, weights,
data validity, or graphon/graph interpretation needed to conclude JSP-000058.
Lean's `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for these declarations.

## Tree LP-Q special case verified (2026-12-13)

`Erdos23.tree_all_cut_lpq_gamma_bound` now proves the Γ bound for
distance-at-least-four ordered endpoint demands on a finite tree, assuming
every vertex-set cut load is at most the actual graph boundary size. It
extracts a unit-capacity cut from each tree edge and applies the checked
tree-distance/cut-family moment argument. This is not the unrestricted LP-Q
claim: the theorem uses an ordered-pair encoding, has not yet formalized its
symmetrization with the standard unordered LP variables, and does not cover
cyclic bipartite supply graphs.

The rational-to-real bridge is now exercised on one actual finite certificate
in `Erdos23.atlas_order6_two_pair_certificate_bound`. The independently
checked Graph Atlas entry is the six-vertex tree with edges
`04, 05, 13, 23, 34`; its eligible pairs are `15, 25`, each of weight 25.
Lean now reconstructs the edge list as `atlas6Graph`, proves its actual
undirected edgeFinset is exactly the five listed unordered edges, and verifies
its five-edge count, explicit bipartition, and triangle-freeness. The
`atlas6Graph_eligible_pair_list_complete` formally proves that the complete
eligible-pair list is exactly `(1,5)` and `(2,5)`, using exact shortest-walk
arguments in Lean; `atlas6CertificatePairs_eq_eligiblePairs` identifies that
list with the certificate's two demands. `atlas6Graph_lpq_weighted_bound`
proves the weighted LP-Q bound directly for this graph, with feasibility over
+every vertex subset and capacities computed from its undirected edgeFinset.
The single cut `{5}` has capacity one and covers both demands, so the bound is
+25. This is a complete graph-specific certificate for this finite instance.
Its 32-cut dual vector has the sole nonzero multiplier 25 at mask 16, the
cut `{5}` of capacity 1, and both upper-bound multipliers are zero. Lean
proves the resulting bound 25 for every real demand vector satisfying that
cut row, and computes that row's capacity and separation facts from the listed
edge/pair data. The stronger `Erdos23.atlas_order6_full_lp_certificate_bound`
defines all 32 vertex cuts, computes every cut capacity from the edge list,
and proves the same objective bound for every real vector feasible on that
complete finite cut system. The graph-defined eligible-pair list is also
+formalized and matched to the certificate demands. This is one finite
+instance, not a Lean
reconstruction of all 72 Graph Atlas certificates.

The expectation-to-existence theorem is only an abstract finite probability
argument. The package-specific cut distribution, edge-cost identification,
and bridge from the weighted cost to the exact bipartization objective still
need to be supplied and checked.
The formalization now identifies the Γ pair set with actual uncut edges and
uses shortest-path distances in the cut subgraph. The remaining central gap
is proving the universal Γ bound for all finite triangle-free graphs.
Separately, no verified translation connects that mathematical Γ sum to the
recovered package's computed LP/SDP rows or supplies the missing exact solver
certificates.

The `c5lift_cache.npz` normalization invariant has now been replayed by
`workspace/erdos23_run/audit/verify_lift_cache.py`: after reconstructing integer
tenths, its 12,172 source columns each have exact count 10 across 94,703 unique
coordinates. `Erdos23.deletion_lift_preserves_total_mass` proves the resulting
column-stochastic matrix preserves total mass. This validates normalization;
the row labels are additionally checked against the recovered order-9 states
in the K7 replay below. Their completeness is established by the extension
check described below.

The K8 replay is at `workspace/erdos23_run/audit/verify_k8_tables.py`. It
checks that the 12,172 supplied order-10 states and 410 supplied order-8 roots
are simple triangle-free graphs with correct edge labels and no isomorphic
duplicates. It independently enumerates all root automorphisms, verifies the
`Mem` weighted orbit partition on 1,635,471 ordered independent-set pairs,
then reconstructs all 1,095,480 ordered deletion pairs and compares every
`Aa`/`Ae` sparse row entry. All 9,981,040 row comparisons match exactly as
integers. This verifies these tables relative to the supplied graph lists.
Completeness of the order-10 state list is established by the extension check
below. The checker saves its hashes and counts in
`workspace/erdos23_run/audit/k8_table_validation.json`.

The 410 order-8 roots' completeness is now independently checked by
`workspace/erdos23_run/audit/verify_k8_root_completeness.py`. Starting from
the 107 triangle-free order-seven Graph Atlas representatives, it enumerates
all 4,283 independent neighborhoods and matches each one-vertex extension
against the supplied roots using independent isomorphism backtracking. Every
extension is represented, every supplied root is reached, and the root set is
checked to contain only simple triangle-free graphs with no isomorphic
duplicates. Since deleting any vertex from an order-eight triangle-free graph
leaves an order-seven triangle-free graph and that vertex's neighborhood is
independent, this verifies the supplied K8 root list is exhaustive, conditional
on the documented completeness of the order-seven Graph Atlas. The exact
result is in
`workspace/erdos23_run/audit/k8_root_completeness_validation.json`.

The K7 replay is at `workspace/erdos23_run/audit/verify_k7_tables.py`. It
recounts all 121,720 single-vertex deletions of the supplied order-10 states,
matches their frequency vectors to all 1,897 lift-cache rows, then
reconstructs every K7 `mass` and `E` entry. All 202,979 mass entries and the
full sparse E matrices (373,395,995 coefficient positions compared) match
exactly. The reconstruction enumerates 1,775,160 labeled root embeddings and
477,621 edge-extension embeddings. Order-nine row representatives are
recovered using `canon.py`, then independently checked for pairwise
nonisomorphism and completeness by `verify_order9_state_completeness.py`. Root
matching and automorphism counts use independent backtracking. Details are saved in
`workspace/erdos23_run/audit/k7_table_validation.json`.

The order-nine completeness checker extends every one of the 410 exhaustive
K8 roots by every independent neighborhood (24,149 extensions) and matches
each extension by independent isomorphism backtracking to one of the 1,897
recovered cache-row representatives. All 1,897 representatives are hit and
pairwise nonisomorphic; each is a simple triangle-free graph. This establishes
that the K7 cache rows cover every order-nine triangle-free graph, conditional
on the verified K8 list and exact row recovery. The checker additionally
checks all 5,757 maximum-cut representatives and finds `Γ ≤ 9²` in every
case, with equality at Γ=81 for a 9-cycle. The exact result is in
`workspace/erdos23_run/audit/order9_state_completeness_validation.json`.

The order-ten completeness checker extends all 1,897 exhaustive order-nine
representatives by every independent neighborhood (163,707 extensions) and
matches each extension by independent isomorphism backtracking to a supplied
order-ten state. All 12,172 supplied states are hit, are pairwise
nonisomorphic, and every extension is represented. Thus the state list used
by the K8 table replay is exhaustive, conditional on the verified order-nine
list. Results are pinned in
`workspace/erdos23_run/audit/order10_state_completeness_validation.json`.

Using this exhaustive state list, `workspace/erdos23_run/audit/verify_order10_gamma.py`
checks the maximum Γ over maximum cuts for all 12,172 order-ten graphs. For a
disconnected graph it sums the componentwise maxima, which is exact because
both maximum-cut size and Γ split over connected components. The checker
examines 27,568 componentwise maximum-cut representatives, finds no violation
of `Γ ≤ 10²`, and attains equality at Γ=100 on the balanced blow-up of `C₅`.
The exact witness and result are saved in
`workspace/erdos23_run/audit/order10_gamma_validation.json`.

For the proposed LP-Q strengthening, `workspace/erdos23_run/audit/verify_lpq_graph_atlas.py`
solves the full cut-constrained LP for each connected bipartite Graph Atlas
representative through order seven. It reconstructs rational primal points
and dual multipliers from the numerical solver output. The independent
`verify_lpq_graph_atlas_certificates.py` checker does not call a solver: it
rebuilds every eligible pair and cut row, verifies all dual cover inequalities
and nonnegativity exactly, and checks the rational dual objective against
`n²`. All 72 graph certificates pass, with maximum certified ratio exactly
one; no LP-Q violation appears in this finite range. The primal solver
candidate check alone would not establish an upper bound; the exact dual
certificates do so for these finite representatives only. The results are
saved in `workspace/erdos23_run/audit/lpq_graph_atlas_validation.json` and
`workspace/erdos23_run/audit/lpq_graph_atlas_certificate_check.json`.

The same LP-Q audit was extended to the exhaustive K8 root list. Of the 410
triangle-free order-eight roots, 182 are connected bipartite graphs. Exact
rational dual certificates were generated for all 182; a solver-free checker
verified the K8 root hash/completeness record, every eligible pair, all 128
cut rows, every dual covering inequality, and each dual objective. All bounds
are at most 64; the largest certified optimum is 50. The generator and
independent checker are `workspace/erdos23_run/audit/verify_lpq_k8.py` and
`verify_lpq_k8_certificates.py`; results are saved in
`workspace/erdos23_run/audit/lpq_k8_validation.json` and
`lpq_k8_certificate_check.json`. This extends finite evidence only and does
not establish the universal LP-Q bound.

The same LP-Q audit has been independently checked at orders nine and ten.
For order nine, the checker validates all 1,897 exhaustive triangle-free
states against the completeness audit, then verifies exact dual certificates
for all 730 connected bipartite graphs. It reconstructs all 256 cut rows per
graph and checks each rational cover inequality and objective; all bounds are
at most 81, and equality occurs. The scripts are `verify_lpq_k7.py` and
`verify_lpq_k7_order9_certificates.py`; the independent check output is
`lpq_k7_order9_certificate_check.json`.

For order ten, the checker validates all 12,172 exhaustive graph states and
verifies certificates for all 4,032 connected bipartite graphs. It checks all
512 cut rows per graph and every rational dual inequality and objective; all
bounds are at most 100, and equality occurs. The scripts are
`verify_lpq_order10.py` and `verify_lpq_order10_certificates.py`; the
independent check output is `lpq_order10_certificate_check.json`. Both
results are finite-order evidence only and do not establish the universal
LP-Q bound or Erdős #23.

The K0/K2/K4/K6 rooted-flag semantics are now independently reconstructed by
`workspace/erdos23_run/audit/verify_lower_root_flag_semantics.py`. For each
root type, it enumerates every triangle-free extension, canonicalizes the
unlabelled extension vertices, reconstructs the diagonal action of the root
automorphism group on ordered flag pairs, and compares the resulting orbit
partition with every `Mem` column. It then rebuilds every `Aa` row over all
12,172 order-ten states by enumerating ordered partitions of the vertices
into the root and two equal extensions. All flag catalogs, 2,900,567 `Mem`
orbits, and `Aa` state rows agree exactly at scales 252, 3,150, 4,200, and
1,260. The result and source hashes are in
`workspace/erdos23_run/audit/lower_root_flag_semantics_validation.json`.
This verifies those tables' rooted-flag meaning; it does not verify that the
floating-point localized PSD search is valid or complete.

The lower-root Cauchy-Schwarz normalization is also checked by
`workspace/erdos23_run/audit/verify_cs_blocks.py`. For all K0/K2/K4/K6 root
types, it independently verifies the supplied root graphs and automorphism
counts, one-orbit-per-`Mem`-column structure and reciprocal orbit weights, and
reconstructs each `Aa` value to the nearest integer on the scales `1/252`,
`1/3150`, `1/4200`, and `1/1260`; the largest scaled residual is below
`2.7e-10`. The reconstructed integer counts have aggregate mass exactly one
for every one of the 12,172 supplied states at each root size. Together with
the flag-semantics replay above, this validates the meaning and exact counts
of these `Aa` tables, but not the PSD rows used by the solver. Results are in
`workspace/erdos23_run/audit/cs_blocks_validation.json`.

`formalization/Erdos23/Loc6RootTypes.lean` now additionally proves that the
encoded K6 adjacency table has exactly 38 rows of six entries, with every
entry less than 64. A restricted-load exact comparison matches every encoded
row to the corresponding `rep` in `fa10/k6mats.pkl`; the pickle SHA-256 is
`9e026c5c674864b66f492c940b8f5e7918e666d9874534fc3b127ffff6b5f18f`. Lean
also proves each decoded representative is triangle-free and the 38 graphs
pairwise nonisomorphic. The latter uses a signature formed from degree counts
and the ordered adjacency sum of degree products; both quantities are proved
isomorphism-invariant, and all 38 signatures are checked pairwise distinct.
The 38 classes are now proved exhaustive, as detailed below.
A new `formalization/Erdos23/Loc6RootOrbit.lean` module provides a formal
15-bit edge encoding for the stored roots. Lean verifies that the edge index
is symmetric and less than 15 for distinct endpoints, that decoding the encoded mask recovers every
adjacency entry of all 38 roots, and that all 720 vertex permutations preserve
the first (empty) root. Lean now exactly counts triangle-free masks in each of
the 32 consecutive blocks of 1,024 masks, proves the block-count list has
length 32 and sums to 5,789, and proves every 15-bit mask has a unique such
block/remainder decomposition. A Lean theorem now identifies the aggregate
block sum with the full-range filtered `Finset` cardinal and proves that
exactly 5,789 of the 32,768 labeled masks are triangle-free.
Lean also computes the automorphism count of each of the 38 stored roots and
checks the exact integer table. The formal orbit-stabilizer theorem now proves
that each orbit of the corresponding Boolean adjacency matrix has size
`720 / aut_count`; the sum of these 38 actual orbit cardinalities is 5,789.
Lean also proves the 38 matrix orbits are pairwise disjoint: an intersection
would yield an isomorphism between two stored roots, contradicting their
verified invariant signatures. It further proves that their actual matrix-
orbit union has cardinality 5,789, using a subtype equivalence with the
disjoint sigma of orbit fibers. Lean also proves that encoding a permuted root
matrix gives the corresponding 15-bit mask relabeling and that every matrix-
orbit element maps into the matching mask orbit. The generic
round trip on simple adjacency matrices gives injectivity.
`Erdos23/Loc6Coverage.lean` proves bijectivity onto the valid masks, then
unique classification of arbitrary triangle-free graphs on six labels.
It classifies each induced six-set in a triangle-free ten-vertex graph,
partitions all 630 outcomes, and proves the three groupwise scalar formulas
with the common denominator 630. The actual serialized data remain outside
the Lean kernel.

The localization replay is at
`workspace/erdos23_run/audit/verify_localization_data.py`. `loc8.pkl`'s `Aa`
and `Ae` columns exactly equal the K8 aggregates divided by 90, and its 48
stored matrices are finite, symmetric, and nonnegative. The seven `loc6`
files form contiguous density intervals from 0.2486 to 0.3197; all 70 matrix
blocks are finite and symmetric, and all coefficient arrays have the expected
shape. A separate independent reconstruction in
`workspace/erdos23_run/audit/verify_loc8_block_semantics.py` now checks the
combinatorial meaning of all 48 `loc8` blocks: it enumerates labeled root
embeddings and ordered flag partitions for all 410 order-eight graph types,
recovers the unnamed flag-coordinate permutation from exact signatures, and
compares all 40,207,880 matrix entries with the integer counts on their
rational scales. Every entry matches; the largest scaled residual is below
`1.24e-9`. A further independent reconstruction in
`workspace/erdos23_run/audit/verify_loc6_block_semantics.py` checks all ten
distinct `loc6` blocks against the 38 order-six triangle-free graph types.
The seven band files have identical block matrices; exact graph-incidence
signatures recover their stored row order, after which all 42,142 entries
match integer counts. The largest scaled residual is below `4.3e-13`. A
further exact-count replay in
`workspace/erdos23_run/audit/verify_loc6_scalar_weights.py` reconstructs the
three scalar weight tables in all seven interval files. For each six-vertex
type `G`, let `C` count six-subsets inducing `G` and each perfect matching of
the remaining four vertices, `E` sum the two matching-edge indicators, and
`P` sum their product. The stored `ll`, `hh`, and `lh` entries match
`(P-lo*E+lo^2*C)/630`, `(P-hi*E+hi^2*C)/630`, and
`(((hi+lo)/2)*E-P-lo*hi*C)/630` over all 12,172 states, 38 types, and seven
bands. The largest stored-float residual is below `8.4e-17`; the integer
counts and decimal endpoints are exact. Both `mcdata` coefficient maps are
exactly symmetric in their matrix coordinates. These checks establish the
stored `loc8` and `loc6` coefficients, not PSD of localized combinations or
the solver's density-band exclusions. Outputs are
`localization_data_validation.json`, `loc8_block_semantics_validation.json`,
`loc6_block_semantics_validation.json`, and
`loc6_scalar_weights_validation.json` in the audit directory.

The polynomial identity used for the Horn proof is given as Parrilo's
copositivity identity in [Example 3.1 of *Copositive geometry of Feynman integrals*](https://doi.org/10.1007/s11005-025-01961-w); its expansion and nonnegative-orthant consequence are both checked in Lean here.

## Package claim-by-claim status

| Package component | Mathematical/computational claim | Formal status |
|---|---|---|
| `fa/solve_fa.py` | Flag-algebra/SDP certificate search; approximate assignment pricing; floating-point `t <= 0` output is described as numerically certified | Not verified. No output certificate, exact residual bounds, or proof of pricing completeness is present. |
| `fa/sdp.py` | Primal-dual interior-point numerical solver and reported gap/residuals | Not verified. Floating-point convergence is not a proof of feasibility or optimality. |
| `fa10/lp10.py`, `lp10b.py`, `inc.py`, `lp13.py` | Finite LP construction, incremental rows/cuts, and a negative optimum on density bands | Not verified as a theorem. Solver inputs/results are floating point; no exact primal/dual certificate or run log is included. |
| `fa10/fastops.py`, `mccuts.py`, `locblocks.py` | Pricing, eigenvalue-based PSD cuts, minimal-counterexample/localization cuts | Not fully verified. The generic statewise PSD sufficient condition is formalized but is false for the stored matrices: an exact rationalized check finds `A[0,0] = -5502579908350221/36028797018963968` in state 0. The package instead claims validity on blow-ups of vertex-minimal counterexamples, whose proof needs the absent `mcdata.pkl` generator and `A`/`B` basis semantics. Therefore the intended cut validity and completeness remain unverified. Pricing searches also use tolerances and do not prove completeness. |
| `fa10/localize.py`, `fa10/locblocks.py` | Localized lower/upper rows, second-order S-lemma row, and stored coefficient tables | Lean formalizes six-subsets of `Fin 10`, their four complementary vertices in increasing order, the three complementary matchings, and the two simple-graph edge indicators selected by each matching. The indicator/adjacency equivalence and exact finite-average identities for the `loc6` `ll`/`hh`/`lh` formulas are proved, as is the 630 cardinality of the six-subset × three-matching sample space. The three `Fin 3` labels have edge sets `01|23`, `02|13`, and `03|12`, matching `PAIRINGS`, and exhaust every fixed-point-free involution on four labels without duplication. All stored `loc8` and `loc6` block entries and all seven `loc6` scalar-weight tables are independently replayed from exact finite graph counts. Exact dyadic checks give maximum scaled matrix errors `86625/70368744177664 < 2^-28` for `loc8` and `495/1125899906842624 < 2^-36` for `loc6`; the `loc6` scalar tables have maximum exact error `1571/19703248369745920000 < 2^-48`. Lean proves the induced graph-type grouping and scalar formulas. For `loc6`, block 0's 38 16×16 count matrices, block 1's 38 12×12 matrices, and block 9's 38 3×3 matrices are kernel-checked against the exact combinatorial counts. The raw pickle float extraction and decoding remain checked by the Python dyadic replayer, not Lean. All ten `loc6` blocks now have Lean count-table semantics; all stored `loc8` block alignment in Lean, graphon semantics, and data-specific PSD certificates remain open. |
| `fa10/horncuts.py` | Horn/copositive inequalities are valid | The canonical 5-cycle matrix identity, Horn copositivity, generic moment averaging, and the abstract ordered embedding/permutation operation are Lean-verified. The exact Python `PERMS` enumeration, embedding into each stored root ordering, NumPy flattening, and loaded profile matrix data remain unformalized. |
| `fa10/canon.py` | Twin-reduction/individualization-refinement canonical labeling and automorphism enumeration | The routine itself has no formal invariance/completeness proof, and its automorphism enumeration is not independently certified. However, the recovered K9 row representatives are checked pairwise nonisomorphic by a separate backtracking isomorphism checker and exhaustive via independent-neighborhood extensions of the complete K8 list. Thus the finite row set has independent external validation; the algorithms and certificate checks are not yet Lean-formalized. |
| `audit/safeload.py`, `selftest.py` | Restricted pickle/NPZ loading and solver/API smoke checks | Not mathematical proofs. The self-test does not validate the LP/SDP theorem or package datasets. |
| `*.pkl`, `c5lift_cache.npz` | Precomputed graph/profile/matrix data consumed by the scripts | Partially checked. K7 `mass` and `E` were reconstructed for all 1,897 order-nine states, whose completeness is independently checked by K8 vertex extensions. K8 roots, `Mem`, `Aa`, and `Ae` were replayed; the 410 K8 roots are independently checked exhaustive via order-seven graph extensions. All 12,172 order-ten states are independently checked exhaustive via order-nine extensions. K0/K2/K4/K6 rooted-flag catalogs, `Mem` orbit semantics, and all `Aa` rows were independently reconstructed exactly; K0/K2/K4/K6 normalization and rational-grid scales were also checked. Lean encodes all 38 K6 root representatives, proves each decoded graph triangle-free and pairwise nonisomorphic, and verifies the adjacency-table shape and value range; a restricted-load comparison matches its rows exactly to `k6mats.pkl`. Lean proves the 38 representatives exhaustive. All 48 `loc8` blocks, all 10 distinct shared `loc6` blocks, and all seven `loc6` scalar-weight tables were reconstructed entry-by-entry; the seven `loc6` files were checked to contain identical block matrices. `mcdata.pkl` dimensions, finiteness, and per-state symmetry were checked, and its first A-state has an exact negative diagonal entry; its embedded `A`/`B` flag semantics and row-generation formula remain unverified because the producer, basis definition, and indexing map are absent. The deletion-lift cache normalization and row alignment against the complete order-nine states passed. Still unverified are localized PSD claims and the intended blow-up validity of `mcdata` cuts. A restricted unpickler was used, with the SciPy CSR constructor explicitly allowlisted for the relevant table reads. |
| `logs/`, `snaps/`, `results/` | Claimed computational results/progress and resumable proof artifacts | The recovered copy has no run logs or results archive. It does contain `snaps/start.pkl`, a 3,313,960-byte nonfinal LP warm-start snapshot (SHA-256 `1ddcf15501efd397a37ba204d24a4d4a990ee4cc59272af32a9b6213d0cae770`), duplicated byte-for-byte in the two package copies. A restricted unpickler reads `T=0.08`, band `[0.285,0.300]`, stored score `s=3.4677128686587516e-5` (positive), 4,519 rules, 3,646 cut definitions, and finite `q`/`qavg` floating-point vectors of length 12,172. Their exact binary64 sums differ from one by `2126102605/302231454903657293676544` and `17470569117/2417851639229258349412352`, respectively; they are approximate solver vectors, not exact probability certificates. This is optimizer state, not an exact certificate or completed band result. |
| `run.sh`, `pack_loop.sh`, `status.sh`, `stop.sh`, usage note, alternate launcher | Operational setup, seven density bands, `T = 0.08`, up to 100,000 search rounds and result packaging | Operational instructions only; the configured bands are not evidence they completed or cover the target domain. The two launchers differ and were retained separately. |
| Erdős Problem #23 | Universal inequality for every finite triangle-free graph | Not proved or formally verified by this package. The bridge from any finite computation to all graph orders is absent. |

Static syntax parsing succeeded for the original 14 package `.py` files; the
solver scripts themselves were not run as proof jobs. The added audit replayers
were run and their exact outputs are recorded separately.

### Rechecked K7/K8 root normalization and exact table replay (2026-12-13)

The current independent replayers were rerun from the recovered package after
adding exact K7 denominator arithmetic and per-state reporting of the stored
representative-root mass totals.

- K7: all 202,979 stored `mass` entries and 373,395,995 sparse `E` coefficients
  match an integer reconstruction across 107 root types and 1,897 order-nine
  states. For a fixed labelled 7-vertex root, the ambient ordered-injection
  count is $9P7 = 181{,}440$, the denominator used in `lp10.py`. The sum of
  masses over one selected representative per *unlabelled* root type is not
  the full injection count: observed row sums range from 68 to 181,440. This
  is expected; those representative-specific embedding events do not partition
  all labelled injections. An initial attempted equality of those totals was
  false and was removed. The reconstructed row indices still use the recovered
  `canon.py`; root isomorphism and automorphism checks use independent
  backtracking.
- K8: all 1,095,480 ordered deletion pairs (90 per each of 12,172 states),
  all 1,635,471 ordered independent-set pairs in `Mem`, and 9,981,040 `Aa`/`Ae`
  sparse rows were checked against independent reconstruction. The integer
  `Aa` totals are exactly 90 for every state, so the /90 mass normalization
  in `lp10.py` is justified by the ordered-pair sample space.
- The table-entry replays are exact integer Python checks, not Lean theorems.
  The sample-space counts themselves are Lean checked by
  `Erdos23.k7_ordered_root_sample_count` and
  `Erdos23.k8_ordered_deletion_pair_sample_count` in
  `Erdos23/K8Normalization.lean`. The replays validate the stored K7/K8
  combinatorial tables and tie those arrays to the denominator semantics;
  they do not validate the floating-point optimizer, the entire flag-algebra
  derivation, or the universal conjecture.

The finite cut-validity step underlying rooted rows is now Lean checked in
`Erdos23/FlagRowSoundness.lean`: for any finite sample distribution and any
event, if every sample-dependent cut has uncut-edge cost at least the
maximum-cut cost, then the event-restricted expected cost is at least that
minimum times the event mass. The theorem
`finite_maximum_cut_root_density_row_sound` also divides both costs by any
common positive denominator, giving the exact finite row shape
`monoDensity >= betaDensity * rootMass`. This formalizes the finite
combinatorial conditioning step behind `mono - T * mass >= 0`. It does not yet
identify the package's stored rows with that abstract formula or pass to
graphon limits.
The five normalization and finite row-soundness declarations are included in the
`#print axioms` audit; they depend only on Lean's standard quotient and choice
axioms.

`Erdos23/IndependentSampling.lean` also proves the total iid tuple-weight
formula, a normalized left-marginal identity, the deletion marginal for each
fixed omitted coordinate, its average over all omitted coordinates, and the
induced-pattern likelihood form for a finite vertex probability space and
edge kernel. This supplies the finite iid with-replacement deletion step.
Still open is the exact identification of these abstract transition
coefficients with the recovered `c5lift_cache.npz` matrix `D`; the
measure-theoretic graphon extension is also not formalized.

`Erdos23/DeletionTransition.lean` now formalizes the finite transition
semantics: for a supplied classifier of order-nine induced graphs, the entry
for an order-ten graph and a classifier label is the exact count of vertex
deletions with that label divided by ten, and the weights sum to one. This is
the mathematical shape of `D`. The Lean file also defines order-nine
unlabelled graphs as a finite quotient by graph isomorphism, so the abstract
transition no longer depends on an arbitrary classifier. It proves that
deleting corresponding vertices from isomorphic source graphs gives the same
unlabelled transition, defines the matrix directly on source and target
quotient classes, and proves every order-ten entry is the corresponding exact
deletion count divided by ten; the resulting transition preserves total mass
for every finite distribution on order-ten classes. It deliberately leaves the cache bridge
explicit: formally map the cache's row and column indices to these quotient
classes and validate every stored coefficient in Lean. The Python replay is
finite evidence for this map but does not discharge that Lean proof obligation.

The existing external evidence is stronger than a row-sum check alone:
`order9_state_completeness_validation.json` records 24,149 independent-
neighborhood extensions of all 410 exhaustive K8 roots, pairwise nonisomorphism
of the 1,897 recovered row representatives, and a hit for every row. The K8
root replay checks 4,283 order-seven extensions; the order-ten replay checks
163,707 extensions of the recovered order-nine representatives. These
independent graph-isomorphism and extension checks reduce reliance on
`canon.py` for semantic validation, but their finite checkers and certificates
have not yet been formalized in Lean.

The same Lean module now sums labeled-pattern likelihoods over each quotient
class and proves the finite edge-kernel deletion consistency identity by
combining this class statistic with the iid skip marginal. Thus the abstract
transition has a direct finite-sampling interpretation. This remains a finite
probability-space result; the analytic passage to arbitrary measurable
graphons has not been formalized.

The producer search was narrowed to the recovered `fa`, `fa10`, `ext`, and
`audit` source trees. `Drow`, `Dcol`, and `Dval` occur in the `lp10.py`
consumer and in the independent replay scripts; no cache writer or
`np.savez` call for this matrix is present in those source trees. The NPZ is
therefore a supplied binary input whose provenance is fixed by its manifest
hash, not a dataset regenerated by the recovered scripts. This does not block
replaying its entries from the graph states, but it removes the original
producer as an independent route for verifying row-order semantics.

To make the remaining row bridge checkable without rerunning `canon.py`,
`audit/export_lift_class_iso_certificate.py` now exports a 3,787,758-byte
certificate containing the 1,897 K9 representatives, all 12,172 K10 source
representatives, a row index and explicit 9-vertex isomorphism permutation for
each of the 121,720 deletions, and exact integer-tenths cache entries. The
separate `audit/verify_lift_class_iso_certificate.py` checker reads only this
JSON plus the input hashes; it independently rechecks all 121,720 isomorphisms,
all 94,703 nonzero matrix entries, and every column sum of 10 without importing
the canonicalizer, pickle loader, NumPy, or SciPy. The current certificate hash
is `8641c2738e406e18d82094d8cf1a0bf70435240effa6654165e687a28951b891`. This is
now a portable finite certificate, but its checker and data are not yet
formalized in Lean.

Machine-readable outputs are
`workspace/erdos23_run/audit/k7_table_validation.json`,
`k8_table_validation.json`, and `k8_normalization_validation.json`.

The `mcdata` producer gap was rechecked against the actual recovered inputs.
`erdos23_run.tar`, `erdos23_run.tar.gz`, and
`archive/erdos23_run.tar.gz` each contain `fa10/mccuts.py`, its compiled `.pyc`,
and `fa10/mcdata.pkl`, but no separately named producer. The source-wide
search finds only the consumer/load path and the packaging list. The compiled
module is CPython 3.13 bytecode (SHA-256
`9dfbd7fd6e202a3fba3d871ea30b8d170bcbf98bb144e94f36805bbd2e319861`); its
unmarshaled code-object tree contains only
the `MC` class and its `__init__`, `row`, and `cuts` methods, so the retained
`.pyc` is also a consumer, not the missing generator. A search for
`mcdata.pkl` and `pickle.dump` in `fa10/` finds the consumer and
checkpoint/result writers, but no writer for `mcdata.pkl`. The two `.tar.gz`
copies have the same SHA-256
`B657326C7BC477F266AD10DC75E8911E6A1C8AA84061A7CC0915EA2CA38625C1`.
This supports the stated limitation: dimensions, finiteness, and symmetry can
be checked from the matrix, but the missing `A`/`B` basis semantics and row
generation rule cannot be independently reconstructed from this package.
The localization-data replay also records an exact counterexample to the
stronger statewise-PSD condition: in state 0, type A, the `(0,0)` entry is the
exact rationalization of the stored binary float
`-5502579908350221/36028797018963968`. Thus the coordinate vector `e₀` has a
negative quadratic value. This rejects that proposed sufficient route; it
does not contradict the package's narrower blow-up claim.

## Dataset-by-dataset verification coverage

The recovered clean package contains 17 pickle files and one NPZ cache. The
following inventory maps each file to the evidence actually available; “exact
replay” means integer/rational reconstruction of the stored combinatorial
quantity, not a Lean proof of the solver's final theorem. The reproducible checker `workspace/erdos23_run/audit/verify_report_input_hashes.py`
writes `report_input_hash_validation.json`. It currently matches all 57 recorded
audit-input hashes to the 18 current data files. That confirms the saved
validation outputs refer to these inputs; it does not rerun the underlying
enumerations.

| Data file | Replayed property | Remaining boundary |
|---|---|---|
| `fa10/k0mats.pkl` | K0 rooted flags, `Mem` orbits, and `Aa` counts reconstructed; normalization checked (`verify_lower_root_flag_semantics.py`, `verify_cs_blocks.py`). | Stored float entries are checked against exact counts with a residual bound; localized PSD rows are not certified. |
| `fa10/k2mats.pkl` | K2 rooted flags, `Mem` orbits, and `Aa` counts reconstructed; normalization checked by the same replayers. | Same PSD boundary. |
| `fa10/k4mats.pkl` | K4 rooted flags, `Mem` orbits, and `Aa` counts reconstructed; normalization checked by the same replayers. | Same PSD boundary. |
| `fa10/k6mats.pkl` | K6 rooted flags, `Mem` orbits, and `Aa` counts reconstructed; normalization checked by the same replayers and used to align `loc6` rows. | Same PSD boundary. |
| `fa10/k7sparse.pkl` | All 202,979 `mass` entries and sparse `E` coefficients reconstructed for 1,897 order-nine states; representatives checked exhaustive by vertex extension (`verify_k7_tables.py`, `verify_order9_state_completeness.py`). | Exact finite table correctness does not imply an all-order inequality. |
| `fa10/k8mats.pkl` | The 410 order-eight roots are checked exhaustive; `Mem`, `Aa`, `Ae`, root normalization, and order-ten rows replayed (`verify_k8_root_completeness.py`, `verify_k8_tables.py`, `verify_k8_normalization.py`). | The checks validate finite combinatorial tables only. |
| `fa10/states10.pkl` | All 12,172 order-ten triangle-free states checked complete via order-nine extensions; state rows used in table replays match (`verify_order10_state_completeness.py`). | Finite order ten is not a universal proof. |
| `fa10/loc8.pkl` | All 48 blocks and `Aa`/`Ae` aggregates reconstructed; 40,207,880 entries compared against integer embedding counts (`verify_localization_data.py`, `verify_loc8_block_semantics.py`). Exact dyadic decoding of distinct binary64 values proves nearest-integer recovery, with maximum scaled error `86625/70368744177664 < 2^-28`. | No formal Lean identification with graphon flag-pair expectations and no PSD certificate for weighted combinations. |
| `fa10/loc6_0.2486_0.2600.pkl` | Block semantics and three scalar-weight tables replayed (`verify_loc6_block_semantics.py`, `verify_loc6_scalar_weights.py`). Exact dyadic checks bound matrix count errors by `495/1125899906842624 < 2^-36` and scalar formula errors by `1571/19703248369745920000 < 2^-48` across all files. The shared integer count matrices in blocks 0, 1, 2, 3, 4, 5, 6, 7, 8, and 9 now match Lean's exact combinatorial counts for all 38 roots. | Raw float extraction remains Python-checked; all ten loc6 count blocks are now Lean-checked; graphon flag-pair semantics and PSD certificates for weighted combinations remain open. |
| `fa10/loc6_0.2600_0.2700.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/loc6_0.2700_0.2800.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/loc6_0.2800_0.2900.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/loc6_0.2900_0.3000.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/loc6_0.3000_0.3100.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/loc6_0.3100_0.3197.pkl` | Same exact checks as the preceding band file. | Same PSD and graphon-semantics boundary. |
| `fa10/mcdata.pkl` | Dimensions, finiteness, and per-state matrix symmetry checked; the exact stored `A[0,0]` entry for state 0 is negative (`verify_localization_data.py`). | `A`/`B` basis meaning and producer are absent; the package's blow-up cut-validity proof cannot be reconstructed. |
| `ext/bundle_x/.../c5lift_cache.npz` | All 12,172 source columns normalize to exact count 10; row alignment checked against the order-nine states (`verify_lift_cache.py`, `verify_k7_tables.py`). | Normalization and row alignment do not prove the final density-band claim. |
| `snaps/start.pkl` | Restricted-load inspection confirms a finite LP warm start with 4,519 rules, 3,646 cut definitions, and two finite order-10 floating-point vectors. Their binary64 sums are within about `8e-15` of one but are not exactly one. Its recorded score is positive, `3.4677128686587516e-5`, for `T=0.08` and band `[0.285,0.300]`. The two recovered copies have the same SHA-256. | It is not a negative-score certificate, contains no exact dual/primal witness or residual bounds, and does not document a completed run. The logs directories are empty and no `results/` archive exists. |

## What a complete formal replay still requires

At minimum, the package must provide an exact certificate for each claimed
density-band exclusion, plus a checker that reconstructs the exact rows from
the datasets and verifies every coefficient, sign, normalization, PSD/Horn
inequality, and strict margin. The certificates must also cover all bands
without gaps, and a proved reduction must connect those exclusions to every
finite triangle-free graph and to the target normalization. The current
package provides none of those replay artifacts, so formalizing its claimed
numerical conclusion is presently underdetermined.

## Additional structural route audit (2026-12-11)

The `xccElephant/erdos23-barriers-order9` v1.0.0 repository was independently
checked. Its exact order-7 rational LDL certificates pass the repository's
Fraction-based checker. A separate Lean file now proves the continuous
four-cycle-density comparison on `[2486/10000, 3197/10000]` by exact real
arithmetic, so the repository's `p(C4)` floating-point grid scan is no longer
needed to justify that one comparison. The theorem is only a local structural
improvement between two upper bounds; it does not connect either bound to
`β(G)` or prove the conjecture.

The repository's other barrier checks are mixed precision: several use
floating-point transcendental functions, numerical tolerances, or sampled
density grids. Those outputs remain reproducible computational evidence, not
exact all-interval certificates. This distinction and the route implications
are recorded in [`ROUTE_REASSESSMENT_2026-12-11.md`](ROUTE_REASSESSMENT_2026-12-11.md).

## Small-order pressure test of the Γ strengthening

`workspace/erdos23_run/audit/verify_small_gamma_atlas.py` exactly checks every
maximum cut, modulo global color reversal, for all triangle-free graphs among
the 1,253 Graph Atlas graphs through order seven. This range contains 1,253
unlabeled simple graphs, of which the checker identifies 1, 1, 2, 3, 7, 14,
38, and 107 triangle-free graphs at orders 0 through 7. It checks 619 maximum-
cut representatives in total. The maximum Γ values are respectively
0, 0, 0, 0, 0, 25, 25, and 49; no checked graph or maximum cut violates
`Γ ≤ N²`. Equality occurs for `C₅` and `C₇` at orders five and seven.
The exact output is in
`workspace/erdos23_run/audit/small_gamma_atlas_validation.json`.

This is a falsification check of the proposed strengthening, not a proof of
it. The graph source is NetworkX's documented Graph Atlas, which contains all
unlabeled simple graphs through order seven ([documentation](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html)).
The exact finite checks through order ten still do not settle the universal Γ
estimate.

An additional checker, `workspace/erdos23_run/audit/verify_k8_root_gamma.py`,
uses the supplied `fa10/k8mats.pkl` roots to check every maximum cut of all
410 listed order-8 triangle-free graphs. It checks 1,370 representatives
modulo color reversal. Their largest Γ is 50, below `8²=64`; the input file
is pinned by SHA-256
`321ea941737fe86b6371d05c695894c3bbd1df8b41f0c46bbd54c133eaae6c01`.
The per-root exact results are saved in
`workspace/erdos23_run/audit/k8_root_gamma_validation.json`. Together with the
root-completeness check above, these finite exact checks establish `Γ ≤ 8²`
for every order-eight triangle-free graph and every maximum cut; they do not
establish the all-order inequality.

For order nine, `verify_order9_state_completeness.py` checks the full recovered
1,897-class list and every maximum cut. It checks 5,757 representatives,
finds maximum Γ=81 (attained by a 9-cycle), and finds no violation of
`Γ ≤ 9²`. The exact result is in
`workspace/erdos23_run/audit/order9_state_completeness_validation.json`.

## Proof-route review and literature status (checked 2026-12-10)

An apparently attractive finite-range route uses a per-root maximum-cut
envelope, an order-10 flag certificate, and blow-up integrality. The claimed
certificate in Ferudun's arXiv:2606.28041 was withdrawn: the arXiv record says
the 8-root rows were not averaged over all root isomorphisms and the 7-root
rows were not normalized. After correcting both, the same program reportedly
does not reach the needed margin. This is **not** evidence that the recovered
package has the identical bug; it means any corresponding root-type row
normalization and symmetrization in its data must be reconstructed and checked
before this style of certificate can be trusted.

As a proof design, the per-root envelope is conceptually stronger than a fixed
cut because it can remain tight on the balanced `C₅` blow-up, while blow-up
integrality gives a clean finite-range conclusion from a strict rational
margin. It is not a route to all orders unless the margin is zero, and the
withdrawn certificate cannot be used as proof. For an all-order proof, the
direct `Γ ≤ N²` route remains the shortest target statement in this project,
but its connected cut-graph inequality is exactly the unproved core. Density
tails plus a new middle-density structural theorem is a credible hybrid;
neighborhood cuts and Clebsch-homomorphism arguments only cover subclasses and
do not yet close that band. Sources and the current status are linked from the
[Erdős Problem 23 research page](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0023),
the [middle-band route notes](https://erdosproblems.ai/wiki/research/triangle_free_bipartization/proof_sketch),
and the [withdrawn arXiv record](https://arxiv.org/abs/2606.28041).


## New exact aggregate P7 diagnostic formalization (2026-12-12)

The generalized theorem `Erdos23.lpq_weighted_dual_certificate_sound` proves weak duality for finite LPs with non-unit upper bounds. In the weighted P7 diagnostic, Lean checks that the four listed pairs are exactly all increasing same-side path pairs at distance at least four, and derives their objective weights, endpoint-product bounds, and six edge-product capacities from the class masses `(8,24,21,23,23,16,9)`. The exact dual value is 13,803, and the primal vector `(115,72,224,72)` is feasible for the aggregate edge-cut/endpoint relaxation and attains it. Hence that relaxation's optimum is exactly 13,803. This is a finite diagnostic only: no claim is made that this primal vector is feasible for every clone-level cut in the full LP-Q, and no all-tree inequality follows.

The aggregation layer has also been formalized: `aggregate_fiber_demands_cut_feasible` proves that unit-bounded clone-pair demands induce base demands bounded by each fiber's cardinality and inherit every cut constraint whose separation is constant on each fiber. The P7 specialization `path7_clone_prefix_lp_bound` sends all six prefix-cut constraints through that map and applies the exact 13,803 dual certificate. Lean now also defines the actual complete-bipartite clone blow-up of P7, proves each prefix cut has the recorded product capacity, and identifies exactly which demand fibers cross each prefix. Consequently `path7_full_clone_lpq_bound` proves the full clone-level LP-Q bound for this one P7 blow-up. It remains a finite diagnostic and does not establish a universal tree or graph inequality.

## Reproduce the checked Lean lemmas

From this directory, run `lake build Erdos23` with the pinned Lean 4.36.0 and
Mathlib v4.36.0 dependencies.

## Lean replay status of the deletion cache certificate (2026-12-13)

A one-file expansion of `lift_class_iso_certificate.json` was abandoned after direct Lean measurements showed over 2.8 GB resident memory and default recursion/heartbeat failures. The data is now emitted in 96 chunks of 128 columns. For chunks 000 and 001, Lean kernel reduction (`decide`) verifies: the listed order-10 source masks are simple triangle-free graphs; all 2,560 deletion witnesses encode valid permutations and preserve every adjacency bit after deletion; and the sparse integer-tenths cache exactly matches the witnessed deletion multiplicities for all 256 columns. All 48 generated theorem declarations were checked with `#print axioms` and each reported no axiom dependencies. This covers those columns only; 94 chunks and the global class-index completeness bridge remain outstanding.

**Progress update (2026-12-13):** the Lean replay now covers certificate chunks 000--003: 512 of 12,172 source states, all 5,120 deletions, and 3,002 cache entries. Every theorem dependency in those four modules was checked with `#print axioms` and reported no axioms. A separately written bit-test / edge-neighborhood implementation also checks the first 16 source states in chunk 004. The external portable checker was rerun successfully over the whole certificate. The remaining 92 Lean chunks and global class-enumeration proof are still open.

**Latest progress (2026-12-13):** 10 of 96 Lean certificate chunks are built, covering 1,280/12,172 source columns, 12,800 deletions, and 8,030 exact cache entries. A `#print axioms` pass checked all 240 declarations in the first ten chunks: all 240 are axiom-free. The portable checker separately passes the full certificate. 86 Lean chunks and the independent quotient-class completeness bridge remain open; the cache replay is not the all-order conjecture proof.

**Resumable build checkpoint (2026-12-13):** the Lean replay has passed chunks 000--012 (13/96): 1,664 source classes, 16,640 deletions, 10,940 sparse cache entries. The queued builder logs 24 axiom-free theorems per chunk; chunks 010--012 took about 131, 131, and 161 seconds. Chunk 013 is live. This remains only the deletion-cache certificate, not the global all-class bridge or conjecture proof.

**Build queue update:** 17/96 certificate chunks are built and audited (2,176 source states; 21,760 deletions; 15,054 nonzero cache entries). All 408 replay theorems report no axiom dependencies. The resumable build-and-audit queue is live on chunk 017; see `workspace/erdos23_run/audit/lift_certificate_replay_build.log`. 79 chunks plus broader package claims remain.

**Queue continuation:** chunk 017 passed; cumulative coverage is 18/96 chunks (2,304 sources, 23,040 deletions, 16,077 cache entries), with 24/24 theorems axiom-free for the new chunk. Chunk 018 is live. `workspace/erdos23_run/audit/finalize_lift_certificate_replay.ps1` will perform the all-module import and full 2,304-theorem axiom audit after the chunk queue.

Latest live state: 19/96 chunks passed (2,432 sources; 24,320 deletions; 17,086 cache entries), with chunk 019 in progress and 77 chunks outstanding.

Queue update: chunk 020 passed; 21/96 chunks now cover 2,688 source states, 26,880 deletions, and 18,864 cache entries. All 24 new theorems are axiom-free. Chunk 021 is active; 75 chunks remain.

Queue update: chunk 021 passed. Coverage is 22/96 (2,816 source states; 28,160 deletions; 19,743 cache entries). Chunk 022 is active; the latest chunk took 189 seconds, increasing the expected wall time for the remaining certificate replay.

Queue update: chunk 022 passed. Coverage is 23/96 (2,944 source states, 29,440 deletions, 20,792 cache entries); chunk 023 is live. The latest chunk took 226.5 seconds, so remaining-time estimates must use the rolling runtime log rather than the earlier 2--4 hour range.

Current checkpoint: chunks 000--034 passed (35/96), covering 4,480 source states, 44,800 deletions, 32,863 exact cache entries. Chunk 035 is active. All completed chunk audits are 24/24 axiom-free; recent runtimes are 209--303 seconds. 61 chunks remain, apart from other package-level obligations.

Latest checkpoint: chunk 035 passed in 263 seconds; 36/96 chunks now cover 4,608 classes, 46,080 deletions, and 33,760 cache entries. Chunk 036 is live. Based on recent 3.5--5 minute runtimes, the remaining cache replay is roughly 3.5--5 hours, before aggregate import and remaining package obligations.

Latest continuation: chunk 036 passed (303.9 s); coverage 37/96 chunks, 4,736 classes and 47,360 deletions. Chunk 037 is live. Recent maximum runtime is about five minutes, so the remaining 59 chunks may require around five more hours; other package obligations remain.

Checkpoint: chunk 038 passed in 275.7 seconds. 39/96 chunks now cover 4,992 sources, 49,920 deletions and 36,535 exact cache entries. Chunk 039 is running; 57 chunks remain.

Queue progress: chunk 039 passed in 239.8 seconds. Coverage is 40/96 (5,120 source states, 51,200 deletions, 37,291 cache entries); chunk 040 is active. The remaining 56 chunks still require replay, then an aggregate import and global axiom audit.

Queue progress: chunk 040 passed in 179.7 seconds; coverage 41/96 (5,248 source states; 52,480 deletions; 38,224 cache entries). Chunk 041 is running; 55 chunks remain.

Queue checkpoint: chunk 042 passed in 196.1 seconds. 43/96 chunks now cover 5,504 sources, 55,040 deletions and 40,405 cache entries; chunk 043 is active with 53 remaining. All per-chunk theorems remain axiom-free.

Queue update: chunk 044 passed in 202.1 seconds. Coverage 45/96 (5,760 sources; 57,600 deletions; 42,467 cache entries). Chunk 045 is live, with 51 chunks remaining.

Queue progress: chunk 046 passed in 208.9 seconds; 47/96 chunks cover 6,016 source states, 60,160 deletions and 44,591 cache entries. Chunk 047 is running, 49 chunks remain.

Halfway checkpoint: chunk 048 passed in 224.8 seconds. 49/96 chunks cover 6,272 sources, 62,720 deletions and 46,730 cache entries. Chunk 049 is active; 47 chunks remain, then full aggregate replay/audit.

Queue update: chunk 050 passed in 221.2 seconds; 51/96 chunks now cover 6,528 sources, 65,280 deletions, 48,919 cache entries. Chunk 051 is running; 45 chunks remain before full cache replay.

Chunk 051 passed in 222.9 seconds: 52/96 chunks complete, 6,656 sources and 66,560 deletions. Chunk 052 is active; 44 chunks remain.

Chunk 052 passed (236.7 s): coverage 53/96, 6,912 sources, 69,120 deletions and 52,252 cache entries. Chunk 053 is active; 43 chunks remain.

Count correction: chunk indices 000--052 equal 53 chunks = 6,784 states and 51,150 cache entries. After chunk 053 passes, coverage is 54/96 = 6,912 states and 52,252 entries. One earlier progress line applied the latter count one chunk too early; the current verifier state is correct through chunk 053, and chunk 054 is running.

Queue update: chunk 054 passed in 250.2 seconds. Coverage 55/96 = 7,040 sources, 70,400 deletions, 53,414 cache entries. Chunk 055 is active; 41 chunks remain.

Queue update: chunk 055 passed (250.4 s), giving 56/96 chunks, 7,168 sources, 71,680 deletions and 54,440 cache entries. Chunk 056 is active; 40 remain.

Chunk 056 passed in 237.3 seconds. Coverage 57/96: 7,296 sources, 72,960 deletions, 55,396 cache entries. Chunk 057 is active; 39 chunks remain.

Chunk 057 passed in 227.6 seconds. Coverage 58/96 = 7,424 sources, 74,240 deletions, 56,354 cache entries. Chunk 058 is active; 38 chunks remain.

Chunk 058 passed in 233.4 seconds. Coverage 59/96: 7,552 sources, 75,520 deletions and 57,416 cache entries. Chunk 059 is active; 37 chunks remain.

Chunk 059 passed in 236.5 seconds. Coverage 60/96: 7,680 sources, 76,800 deletions, 58,539 cache entries. Chunk 060 is active; 36 remain.

Chunk 060 passed in 262.2 seconds. Coverage 61/96: 7,808 sources, 78,080 deletions, 59,718 cache entries. Chunk 061 is active; 35 remain.

Chunk 061 passed (238.6 s): 62/96 chunks, 7,936 sources, 79,360 deletions and 60,797 cache entries. Chunk 062 is active; 34 remain.

Chunk 062 passed (242 s): 63/96, 8,064 sources, 80,640 deletions, 61,841 cache entries. Chunk 063 is active; 33 remain.

Chunk 063 passed in 252.1 seconds. Coverage 64/96 = 8,192 source states, 81,920 deletions, 62,923 cache entries. Chunk 064 is active; 32 remain.

Chunk 064 passed (262.9 s): 65/96, 8,320 sources, 83,200 deletions, 64,038 cache entries. Chunk 065 is active; 31 chunks remain.

Chunk 065 passed (242.5 s), bringing coverage to 66/96: 8,448 sources, 84,480 deletions and 65,201 cache entries. Chunk 066 is active; 30 remain.

Chunk 066 passed in 246.5 seconds: 67/96 chunks, 8,576 sources, 85,760 deletions, 66,414 cache entries. Chunk 067 is active; 29 remain.

Chunk 067 passed in 255.9 seconds; coverage 68/96 (8,704 sources, 87,040 deletions, 67,458 cache entries). Chunk 068 is active; 28 remain.

Chunk 068 passed in 259.7 seconds. Coverage 69/96: 8,832 sources, 88,320 deletions, 68,516 cache entries. Chunk 069 is active; 27 remain.

Chunk 069 passed in 285.3 seconds. Coverage 70/96: 8,960 sources, 89,600 deletions, 69,588 cache entries. Chunk 070 is active; 26 remain.

Chunk 070 passed in 292.4 seconds; coverage 71/96 (9,088 sources, 90,880 deletions, 70,639 cache entries). Chunk 071 is active; 25 remain.

Chunk 071 passed (269.5 s). Coverage 72/96 = 9,216 source states, 92,160 deletions and 71,694 cache entries. Chunk 072 is active; 24 remain.

Chunk 072 passed (288.4 s): coverage 73/96, 9,344 sources, 93,440 deletions and 72,639 cache entries. Chunk 073 is active; 23 remain.

Chunk 073 passed in 260.5 seconds. Coverage 74/96: 9,472 source states, 94,720 deletions, 73,439 cache entries. Chunk 074 is active; 22 remain.

Chunk 074 passed (269.3 s): 75/96 chunks, 9,600 sources, 96,000 deletions, 74,413 cache entries. Chunk 075 is active; 21 remain.

Chunk 075 passed in 321.4 seconds. Coverage 76/96: 9,728 sources, 97,280 deletions, 75,476 cache entries. Chunk 076 is active; 20 remain.

Chunk 076 passed in 287.7 seconds. Coverage 77/96: 9,856 source states, 98,560 deletions, 76,532 cache entries. Chunk 077 is active; 19 remain.

Chunk 077 passed (288 s), bringing coverage to 78/96: 9,984 source states, 99,840 deletions and 77,477 cache entries. Chunk 078 is active; 18 remain.

Chunk 078 passed (306.3 s). Coverage 79/96: 10,112 source states, 101,120 deletions, 78,515 cache entries. Chunk 079 is active; 17 remain.

Chunk 079 passed in 346 seconds. Coverage 80/96: 10,240 sources, 102,400 deletions, 79,529 cache entries. Chunk 080 is active; 16 remain.

Chunk 080 passed (299.3 s total). Coverage 81/96: 10,368 sources, 103,680 deletions and 80,651 cache entries. Chunk 081 is active; 15 remain.

Chunk 081 passed (305.4 s), giving 82/96 chunks, 10,496 sources, 104,960 deletions and 81,709 cache entries. Chunk 082 is active; 14 remain.

Chunk 082 passed in 304.6 seconds. Coverage 83/96: 10,624 sources, 106,240 deletions, 82,614 cache entries. Chunk 083 is active; 13 remain.

Chunk 083 passed in 309.2 seconds. Coverage 84/96: 10,752 sources, 107,520 deletions, 83,588 cache entries. Chunk 084 is active; 12 remain.

Chunk 084 passed in 324.9 seconds. Coverage 85/96: 10,880 sources, 108,800 deletions, 84,322 cache entries. Chunk 085 is active; 11 remain.

Chunk 085 passed (266.8 s). Coverage 86/96: 11,008 sources, 110,080 deletions, 85,257 cache entries. Chunk 086 is active; 10 remain.

Chunk 086 passed (286.4 s), reaching 87/96 chunks, 11,136 sources, 111,360 deletions, 86,376 cache entries. Chunk 087 is active; 9 remain.

Chunk 087 passed in 300.9 seconds. Coverage 88/96: 11,264 sources, 112,640 deletions, 87,473 cache entries. Chunk 088 is active; 8 remain.

Chunk 088 passed in 297.7 seconds; 89/96 chunks now cover 11,392 sources, 113,920 deletions and 88,596 cache entries. Chunk 089 is active; 7 remain.

Chunk 089 passed in 312.3 seconds. Coverage 90/96: 11,520 source states, 115,200 deletions, 89,659 cache entries. Chunk 090 is active; 6 remain.

Chunk 090 passed (314.4 s), reaching 91/96 chunks, 11,648 sources, 116,480 deletions and 90,614 cache entries. Chunk 091 is active; 5 remain.

Chunk 091 passed in 313.5 seconds. Coverage 92/96: 11,776 sources, 117,760 deletions, 91,680 cache entries. Chunk 092 is active; 4 remain.

Chunk 093 of the Lean replay passed: 93/96 chunks, 11,904 source states, 119,040 deletion witnesses, and 92,647 exact cache entries are covered; its 24 theorems are axiom-free under the recorded `#print axioms` check. The independent portable Python checker was rerun successfully against the certificate (SHA-256 `8641c2738e406e18d82094d8cf1a0bf70435240effa6654165e687a28951b891`): it checked 12,172 states, 121,720 deletion isomorphisms, 94,703 cache entries, and all column sums. These checks validate finite lift-cache semantics and do not establish the universal LP-Q bound or Erdős #23. Chunk 094 is active.

Chunk 094 passed: 94/96 chunks, 12,032 source states, 120,320 deletion witnesses, and 93,670 cache entries; all 24 replay theorems in this block are axiom-free. Chunk 095 is the final block and is now building. The independent Python certificate checker has also passed for all 12,172 states and all 121,720 deletion isomorphisms.


Lift-cache certificate replay completed on 2026-12-14. The first attempt on final chunk 095 failed because the generator asserted 128 source rows although the certificate contains only 12 rows in that final chunk. This was a replay-boundary bug, not a counterexample: the source array length is 12, and the remaining 116 positions were out of range. The generator now reads the actual certificate state count and emits a 12-row final block; all three final-block checks then passed. Finalizer verified chunks 000-009 against the 240-line saved axiom audit and chunks 010-095 against the per-block build log: 96 chunks, 12,172 actual order-ten states, 2,283 axiom-free Lean theorems, 121,720 deletion witnesses, and 94,703 exact cache entries. The independent JSON checker also passed all deletion isomorphisms and column sums. This closes only the finite lift-cache replay task; it does not verify the optimizer, density-band exclusions, graphon passage, or the universal conjecture.

Whole-project Lean audit rerun (2026-12-14): `lake build Erdos23` completed successfully (3,466 jobs). The root file contains 350 `#print axioms` checks; the captured run produced 350 records, with 343 declarations depending only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and seven reporting no axioms. A source scan found no `sorry`, `admit`, custom `axiom`, or custom `opaque` declarations in `Erdos23/*.lean`. This establishes build/kernel-check status for the imported Lean library, not that its conditional hypotheses follow from the recovered floating-point package. The unresolved bridge remains the absent exact optimizer certificate and missing all-order/graphon reduction.


The Lean data transport layer was checked separately by `workspace/erdos23_run/audit/verify_lift_lean_data_export.py`. It parses every generated Lean literal and compares it element-by-element with the hashed JSON source: 1,897 order-nine rows, 12,172 order-ten rows, all 121,720 packed deletion witnesses, and all 94,703 packed cache entries match exactly across 96 chunks. It also checks the three embedded hashes and confirms the final chunk has 12 states. This closes the JSON-to-Lean literal transcription check with an independent script; it does not prove the Python parser/checker itself inside Lean, nor the absent optimization claims.

`loc6` empty-four-root matrix coverage update (2026-12-14): `Erdos23.Loc6FourEmptyRootGraph7` now proves the full 16×16 stored matrix for root ID 7 by kernel reduction of the exact permutation sum; `lake build Erdos23.Loc6FourEmptyRootGraph7` passed (77 s). The root project now imports and audits this theorem. Together with the existing exact roots 0–6 and the zero matrices for IDs 23–37, 23/38 matrices in this block are now fully verified entrywise; IDs 8–22 (15 matrices) remain. The full `lake build Erdos23` then passed (3,468 jobs), and the refreshed 351-entry axiom audit reports only standard Lean axioms, with zero custom dependencies.

Completed the empty-four-root `loc6` table audit (2026-12-14). Direct Lean replays now prove the complete 16×16 exact permutation-count matrices for root IDs 8–22; each of the 15 modules passed its kernel build and per-theorem `#print axioms` check. With the previously verified IDs 0–7 and the no-independent-four proof for IDs 23–37, all 38 root-indexed matrices in `Loc6FourEmptyRootCountTable` are now kernel-verified. The separate mapping from these root IDs to the serialized block-0 row order remains checked by the exact Python replayer, not Lean. The root project imports all 15 new modules and audits their theorems. Final `lake build Erdos23` passed (3,498 jobs); 366 root axiom records were checked, all dependencies are among `propext`, `Classical.choice`, and `Quot.sound`, and there are no `sorry`, `admit`, or custom axiom/opaque declarations. The remaining localization-data work concerns the other nine `loc6` blocks, all `loc8` block semantics inside Lean, continuous graphon interpretation, and the absent data-specific PSD/SDP certificates.





The serialized block-0 row-order certificate is now checked inside Lean. `verify_loc6_block_semantics.py` emits the ten exact total-mass signatures for each of 38 graph roots, the corresponding 38 serialized-row signatures, and the graph-to-row map. `Loc6StoredRowAlignment.lean` proves the dimensions, map bijection, signature alignment, and uniqueness of both signature lists by kernel reduction. `verify_loc6_row_signature_lean_export.py` confirms the Lean literals exactly match the successful report JSON, which records hashes for `k6mats.pkl` and all seven `loc6` files. The matrix data extraction and float-to-integer rounding still rely on the independent Python checker; the new Lean result formalizes the row-map certificate, not every stored matrix entry. After adding this module, `lake build Erdos23` passed (3,500 jobs); the refreshed root audit has 372 records, with only standard Lean axiom dependencies and no custom dependencies. The six new declarations are audited.

Block-0 integer count linkage update (2026-12-14): the generated
`Loc6Block0RootAlignment.lean` contains 38 independent equalities, one for
each root ID, comparing its 16×16 exact permutation-count matrix with the
independently reconstructed integer table. Each root equality passed
`decide +kernel`; `verify_loc6_block0_lean_export.py` confirmed all 9,728
Lean integer literals match `loc6_block_semantics_validation.json`. The main
`Erdos23` project now imports and audits these declarations. A fresh
`lake build Erdos23` passed (3,504 jobs); `lake env lean Erdos23.lean` emitted
410 axiom records: 398 use only Lean's standard `propext`, `Classical.choice`,
and `Quot.sound`, 12 report no axioms, and none use custom axioms. A proposed
single theorem aggregating all root matrices was resource-heavy and was
discarded in favor of the 38 checked component equalities. The Lean result
reaches the integer table only; its extraction from the original pickle's
binary64 matrices remains supported by the exact Python dyadic replay. Blocks
2–8, graphon semantics, and the optimizer certificates remain open.

Block-1 count semantics update (2026-12-14): `Loc6Block1Root1.lean` defines
the 720-permutation count for embeddings of the one-edge four-vertex root and
the two complementary one-vertex flags. A first failed equality exposed an
omitted permutation on the two complement vertices in the new definition; the
definition was corrected, and the exact root-1 12×12 matrix then passed Lean.
The generator emitted one isolated theorem module for each of the other 37
root IDs, and all 38 root matrices now pass `decide +kernel`. The independent
export checker matched all 5,472 integer entries and the denominator 720 to
the exact reconstruction JSON. All modules are imported by `Erdos23.lean` and
included in its fresh audit. `lake build Erdos23` passed (3,582 jobs); the
448-declaration audit found 436 declarations with only standard Lean axiom
dependencies, 12 axiom-free declarations, and no custom dependencies. The
original pickle's float extraction remains Python-checked, and blocks 2–8,
the `loc8` formal data semantics, graphon passage, and exact optimizer
certificates remain open.



Block-2 count semantics update (2026-12-14): all 38 root-indexed 10×10
matrices are now proved in separate Lean modules. Each theorem identifies the
exact 720-permutation embedding count with its exported integer table. The
independent export verifier matched all 3,800 entries, denominator 720, and
reconstruction JSON. A fresh `lake build Erdos23` passed (3,660 jobs). The main
file now has 486 `#print axioms` checks;
`verify_root_lean_axiom_audit.py` matched every command to a fresh Lean output:
474 use only `propext`, `Classical.choice`, and `Quot.sound`, 12 have no axiom
dependencies, and none use custom axioms. Blocks 3–8 remain without Lean
entrywise semantics. This closes the integer count-table comparison for block
2, while binary-float extraction still relies on the independent exact Python
rounding checker. It does not establish the optimizer's mathematical claims,
the graphon interpretation, LP-Q, or Erdős #23.


Block-3 count semantics update (2026-12-14): all 38 root-indexed 9×9
matrices have per-root Lean proofs enumerating the exact 720 vertex
permutations. The verifier matched all 3,078 integer entries, denominator 720,
and exported Lean literals against the reconstruction JSON. `lake build
Erdos23` passed (3,738 jobs). A fresh root `#print axioms` run was matched
command by command: 524 checks, 512 standard-dependency declarations, 12
without axiom dependencies, and zero custom dependencies. Blocks 4–8 remain
open for entrywise semantics; the optimizer, graphon interpretation and
universal LP-Q gaps remain untouched by this finite-table result.


Block-4 count semantics update (2026-12-14): all 38 root-indexed 8×8
matrices now have exact Lean permutation-count proofs. The export checker
matched 2,432 entries and denominator 720 against reconstruction JSON. The
full `lake build Erdos23` passed (3,816 jobs). A refreshed root audit matched
all 562 `#print axioms` checks: 550 depend only on standard Lean axioms, 12
have no axiom dependencies, and zero custom dependencies were found. Blocks
5–8 still need entrywise Lean semantics; the continuous graphon bridge,
package-specific optimization certificate, and universal LP-Q claim remain
unproved.


Block-5 count semantics update (2026-12-14): Lean now proves the exact 7×7
permutation-count matrix for each of the 38 six-vertex roots. The export
verifier matched all 1,862 entries and denominator 720 to the independent
reconstruction. `lake build Erdos23` passed (3,894 jobs). The fresh root audit
matched all 600 `#print axioms` commands: 588 standard-dependency results, 12
with no axiom dependencies, and zero custom dependencies. Blocks 6–8 remain
for entrywise Lean semantics; graphon interpretation, missing optimization
certificates, and the universal LP-Q proof are still separate open gaps.


Block-6 count semantics update (2026-12-14): all 38 9×9 root matrices now
have exact Lean proofs by enumerating the 720 permutations. The export
verification matched all 3,078 entries and denominator 720 to reconstruction
JSON. The whole project passed `lake build Erdos23` (3,972 jobs). A fresh root
audit matched all 638 `#print axioms` commands: 626 use only standard Lean
dependencies, 12 depend on no axioms, and none use custom axioms. Only loc6
No loc6 count block remains without entrywise Lean semantics; the broader package gaps
remain open.

Block-7 count semantics update (2026-12-14): all 38 root-indexed 15×15 matrices
are now checked by Lean against the exact permutation-count definition. Proofs
were compiled row by row to keep memory bounded. The independent export
verifier matched all 8,550 integer entries, denominator 180, and reconstruction
JSON. The full `Erdos23.lean` audit passed: 676 `#print axioms` records, 664
with only standard dependencies, 12 without axiom dependencies, and no custom
dependencies. Original binary64 extraction remains covered by the exact
Python dyadic replay. Together with block 8, this closes loc6 finite count semantics.
continuous graphon identification and data-specific PSD/SDP certificates
remain outstanding.

Block-8 count semantics update (2026-12-14): all 38 root-indexed 10×10
matrices are now checked by Lean against the exact permutation-count
semantics. The independent export verifier matched all 3,800 integer entries,
denominator 180, and reconstruction JSON. All 38 module `.olean` files are
fresh relative to their generated Lean sources, and all 38 imports and
`#print axioms` declarations are registered in `Erdos23.lean`. The combined
root audit passed with 714 records: 702 use only standard Lean axioms, 12
have no axiom dependencies, and zero have custom dependencies. Together with
block 7, this completes Lean entrywise count semantics for every `loc6` block
0–9. Original pickle float decoding remains backed by the exact Python dyadic
replay; the continuous graphon interpretation, package-specific PSD/SDP
certificates, and universal LP-Q/conjecture bridge remain open.

## LP-Q sparse certificate formalization update (2026-12-14)

The 104 generated wide-block Lean modules compiled successfully. The aggregate audit compiled 9,888 theorems (4,944 exact certificate checks plus 4,944 real-primal bound theorems); the audit found only the standard dependencies `propext`, `Classical.choice`, and `Quot.sound`, with zero custom axioms. The independent exact Python verifiers passed for 72 Graph Atlas graphs, 182 order-eight bipartite supports, 730 order-nine supports, and 4,032 order-ten supports. These establish finite exact dual-certificate validity for the exported instances.

Scope limit: the Lean bounds apply to each supplied finite LP instance. The mapping from the graph data to complete demand lists, and reconstruction of the claimed same-side shortest-path distances, still rely on external checkers. Neither the universal LP-Q statement nor the universal Γ bound has been proved, so the Erdős #23 conjecture remains open in this formalization.

Route review: LP-Q is a stronger proposed statement used as one attempted route; the reverse implication is not established. Pause further expansion of finite LP-Q examples after this batch. The next mathematical target is the Γ bound under the actual maximum-cut extension constraints (triangle-free edge additions, maximum-cut optimality, and actual demand pairs), alongside a direct max-cut formulation as an independent route. The finite certificate batch took minutes to compile; no meaningful ETA can be assigned to the remaining universal proof from source line count or disk size.

## Full Lean kernel audit and route review (2026-12-14)

The initial default-facet `lake build Erdos23` failed under the broad parallel build, with transient missing `.olean`/`.olean.private` reads and `std::bad_alloc`/stack-overflow exits. These were not accepted as proof failures: each listed target was rebuilt separately. All 38 `Loc6Block7Root` and all 38 `Loc6Block8Root` modules now have fresh `.olean` files; the one Lake exit-1 on Block7 Root9 was independently rerun by `lake env lean` and exited 0. All eight other failed Atlas/sparse targets also passed separate Lake builds. The full OLean target `lake build +Erdos23:olean` then succeeded (4,374 jobs).

The root axiom log was regenerated from current `Erdos23.lean`; the prior 714-entry log was stale and omitted the 72 Atlas checks. The current audit passes all 786 source checks: 774 declarations depend only on `propext`, `Classical.choice`, and/or `Quot.sound`; 12 report no axiom dependencies; none use custom axioms. The sparse LP-Q audit independently passes all 9,888 certificate/check-bound theorems across 104 modules, with zero custom axioms. The four exact Python verifiers also pass for the finite Graph Atlas/order 8/order 9/order 10 data.

Scope remains limited: sparse-certificate Lean theorems prove exact dual arithmetic for the supplied finite instances, while graph-state completeness and same-side distance reconstruction still depend on external checkers. The package's universal LP-Q claim and the universal Γ bound remain unproved; therefore the original Erdős #23 theorem is not complete. Other unresolved package claims listed above (including the continuous graphon identification and data-specific optimization certificates) also remain outside this kernel audit.

Route correction: the max-cut-to-LPQ feasibility bridge is already formalized, but the universal LP-Q statement is only a stronger proposed route, with no established reverse implication. Do not measure progress by adding more finite LP-Q samples. The next proof target is the Γ bound for actual triangle-free maximum-cut extensions, keeping direct max-cut inequalities as an independent route.

## LP-Q graph-semantics formalization (in progress, 2026-12-14)

An independent BFS reconstruction has checked the graph-level meaning of all 4,944 sparse LP-Q records: each record is connected bipartite, and its stored demand pairs and weights exactly match same-side distances at least four and `(distance + 1)^2`. The Lean certificate now carries side colors, all-pairs distances, and parent pointers and checks these fields; a generic Lean theorem identifies the accepted labels with shortest-walk distances. K8, K7/order-9, and order-10 first 48-instance blocks each compiled successfully. Full replay across 104 blocks is running sequentially. The earlier classical checker attempt failed because its `Decidable` value contained `Classical.choice`; the corrected checker uses a computational adjacency test and an explicit decidability instance.

The complete finite replay is not yet verified. Even if it passes, graph enumeration completeness, the universal LP-Q bound, the Γ estimate, the continuous graphon/optimizer claims, and the original conjecture are distinct unresolved obligations.

## External route/status recheck (2026-12-14)

A fresh literature/status check found no full solution and a useful route correction. The current Erdős Problems page states that the general problem is still open; its three recorded claims are partial: the Balogh–Clemen–Lidický density tails, Ferudun's finite-range claim through `N=200` (unreviewed, with an incomplete certificate replay), and an all-order transfer for the two density tails. The middle density interval remains uncovered by those results.

A newer `Erdős-23 Vega` proof page establishes a sharp weighted statement for graphs homomorphic to a Vega-template family, and explicitly says that unrestricted triangle-free graphs remain open. The middle-density research notes also report exact obstructions to some low-root/profile-envelope approaches and identify a remaining full-band gap. These are valuable structural leads, not a proof of the package's numerical certificate or of the conjecture.

Research consequence: keep formalizing the finite package, but measure mathematical progress against the unrestricted middle-density case. LP-Q remains one possible direct route; it should not be the sole route. In parallel, examine whether near-extremal counterexamples can be reduced to the Vega/Andrásfai template families, or whether their verified weighted cut bounds can combine with the known density tails. No such reduction is currently established in Lean.

Sources checked: [Erdős Problem 23 current assessment](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0023), [middle-density research notes](https://erdosproblems.ai/wiki/research/triangle_free_bipartization), [Vega-template proof and its stated scope](https://itsdavis.com/solved-conjectures/results/erdos-23-vega/proof/), and [Ferudun's finite-range claim record](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0023/claims/2026_06_26_ferudun).

## Completed replay and route correction (2026-12-15)

The graph-semantics replay is complete for all 4,944 exported instances. The 19,776 sparse checks and 808 root axiom checks passed with no custom axioms. Enumeration completeness and correspondence with original source state files remain external. The finite results do not prove universal LP-Q.

The independent five-cycle homomorphism route is formalized in `Erdos23/CutTransfer.lean` as `exists_fiveCycle_bipartizing_deletion`. It covers graphs with the stated homomorphism. No reduction of all triangle-free graphs to this class is established. The missing optimizer certificates, original manuscript files, and universal proof obligations listed above remain unresolved.

## Five-cycle coverage obstruction (2026-12-15)

The root axiom audit now passes 808 declarations with zero custom axioms.
The Lean file Erdos23/Myc5Obstruction.lean verifies an 11-vertex triangle-free
graph that does not admit a homomorphism to the five-cycle. Thus the
five-cycle route is a verified special case, with a verified obstruction to
this particular universal extension. The graph itself is not a counterexample
to the conjecture.


## Weighted route audit (2026-12-15)

The root axiom audit passes 817 declarations with no custom axioms. The
weighted five-cycle result and the obstruction to a universal five-cycle
homomorphism are Lean-checked. They do not resolve the unrestricted theorem.
The external three-colour result is described at
https://itsdavis.com/solved-conjectures/results/erdos-23-vega/three-colours/ .
Its six-draw certificate and switching argument have not been imported or
independently verified here. The source explicitly limits its scope to
three-colourable graphs. Treat it as a candidate route requiring audit.

### Independent three-colour source replay (2026-12-15)

The external three-colour result's supplied checker and JSON were obtained and
run independently. The checker exited 0 and reported 307 orbits, 622,995
labelled states and largest average -16135989855478977257/16204387500.
The input hashes and source revision are recorded in
`../workspace/erdos23_run/audit/external_three_colours/AUDIT.md`.
The analytic switching inequalities, code-to-score correspondence and orbit
completeness have not been formalized. The result is explicitly limited to
three-colourable triangle-free graphs. The Mycielski example proves this
condition cannot be assumed for arbitrary triangle-free graphs.

### Sparse case (2026-12-15)

The root audit passes 820 declarations with no custom axioms. A separate
Lean proof in `Erdos23/WeightedHalfCut.lean` establishes the deletion bound
for graphs with at most `2|V|²/25` edges, by averaging all two-colourings.
This is a sufficient density condition and leaves the remaining cases open.
