# Formalization status

## Current scope correction (2026-12-14)

Do not estimate the remaining work from repository size, Lean line count, or
the old resumable-build checkpoints below. Those checkpoints are historical;
the order-ten lift-cache replay is now complete: 96/96 chunks, 12,172 states,
121,720 deletion witnesses, 94,703 exact cache entries, and 2,283 Lean
theorems. The root project currently records 714 `#print axioms` checks.

The remaining work belongs to different categories and has no single useful
duration estimate:

- **Finite replay and table arithmetic:** the recorded lift cache and all ten
  `loc6` count blocks are checked. Python-to-Lean input generation still has
  independent-trust boundaries where explicitly noted below.
- **Missing original-run evidence:** the recovered files contain no final
  solver log or exact rational certificate for the original density-band
  LP/SDP run. Separate finite LP-Q diagnostic certificates do exist and are
  checked below; they do not certify that original run.
- **Mathematical proof gap:** the universal LP-Q bound and its connection to
  the graphon/flag-algebra data remain open. This is research, not a backlog
  with a defensible calendar estimate.
- **Exploratory formalization:** local lemmas should be pursued only when they
  discharge a named bridge to the preceding goals. The uncompiled
  `FourCycleMomentBridge.lean` draft has failed its first Lean check and is
  not a verified result; do not count it as progress until repaired and
  connected to a graph decomposition theorem.

This separation replaces earlier mixed estimates such as “weeks” or
“multi-hour”: they described different scopes at different checkpoints and
must not be read as a current total estimate.

**Finite LP-Q certificate update (2026-12-14):** the 72 Graph Atlas, 182 K8,
730 order-nine, and 4,032 order-ten exact dual certificates now have Lean
kernel checks for their exported edge/demand/weight data, every reconstructed
cut capacity, every rational cover inequality, and the exact objective bound
by `n²`. The 4,944 K8/order-nine/order-ten checks use sparse exact rational
multipliers and pass a separate `#print axioms` audit with no custom axioms.
The independent Python certificate checkers and completeness audits also
pass. The Lean checks do not yet prove that each exported demand list is
exactly the graph's same-side distance-at-least-four set, or formalize the
source pickle decoding and graph-catalog completeness. The new check modules
are imported by `Erdos23.lean`; a full root rebuild is still blocked by
missing pre-existing `Loc6Block7Root1.olean` and related module outputs.

## Lean-checked results

`Erdos23/ResidueProduct.lean` proves `Erdos23.product_pair_bound`:

For a finite type `ι`, nonnegative real `q`, functions `f,g : ι → ℝ`,
pointwise bounds `q ≤ f i * g i`, and equal products `∏ i, f i = ∏ i, g i`,
we have `q ^ card(ι) ≤ (∏ i, f i) ^ 2`.

`Erdos23/LinearCertificate.lean` proves two further lemmas:

- `Erdos23.finite_weighted_row_certificate_sound`: if nonnegative rational
  weights combine finitely many score rows to at most `-δ` on every atom,
  where `δ > 0`, then every probability distribution has negative expected
  score on at least one row.
- `Erdos23.negative_score_implies_ratio_bound`: if
  `cutMass - 2 * threshold * rootMass < 0` and `rootMass > 0`, then
  `cutMass / (2 * rootMass) < threshold`.

`Erdos23/Localisation.lean` verifies the scalar part of the localized rows:

- `Erdos23.localized_band_scalars` proves the lower, upper, and product
  factors nonnegative when `lo ≤ rho ≤ hi` and the event mass is nonnegative.
- `Erdos23.localized_slemma_expansion` checks the exact expansion of the
  second-order row used in `fa10/localize.py`.
- `Erdos23.localized_slemma_from_disjoint_factorizations` explicitly takes
  the three root/edge probability factorizations as hypotheses and derives
  the second-order row's product form.
- `Erdos23.localized_slemma_from_finite_product_sampling` derives those
  factorizations from a finite product model with independent root and edge
  blocks, then proves the localized row identity.
- `Erdos23.localized_slemma_from_finite_vertex_sampling` specializes the
  result to two independent ordered vertex-pair samples under one finite
  vertex weight and edge kernel.
- `Erdos23.localized_rows_nonneg` combines these facts to prove all three
  scalar row expressions nonnegative.

The localization lemmas assume the disjoint-event probability
factorizations (for example, `P(G ∧ e_ab) = P(G) * rho`) that identify the
package's graphon rows with these scalar expressions. The precomputed `loc8`
and `loc6` coefficient tables are now independently reconstructed by exact
finite graph-count replayers, including all seven `loc6` scalar-weight
tables. Lean also proves that expectations factor across two and three
independent finite coordinate blocks, and the localized S-lemma theorem
explicitly consumes the resulting factorisation identities. The remaining
formalization gap is the model-specific construction identifying the package's
sampled graphon events with those finite product blocks.

`Erdos23/Horn.lean` and `Erdos23/HornEmbedding.lean` prove:

- `Erdos23.horn_cubic_identity` verifies the exact cubic identity for the
  5-cycle Horn quadratic form.
- `Erdos23.horn_copositive` proves that form nonnegative on every
  nonnegative rational vector, validating the copositivity assumption for
  the package's Horn cut family.
- `Erdos23.horn_cycle_matrix_agrees` verifies that the standard 5-cycle
  matrix with entries `-1` on cycle edges and `1` elsewhere has exactly the
  quadratic form used in the copositivity proof.
- `Erdos23.horn_embedded_quadratic_agrees` and
  `Erdos23.horn_embedded_copositive` transfer this exact form and its
  nonnegativity to any ordered assignment of the five cycle positions into a
  larger root set. This formalizes the abstract embedding/permutation step.
  It does not verify the package's concrete `PERMS` enumeration, NumPy
  flattening, or that loaded `Aa`/`Mem` arrays implement that map.

The weighted moment-averaging step is also checked below. The code's concrete
permutation enumeration and correctness of the stored profile matrices remain
separate obligations.

`Erdos23/MomentMatrix.lean` proves
`Erdos23.weighted_copositive_moment_nonneg`: a nonnegative weighted sum of
rank-one moment matrices pairs nonnegatively with any quadratic form that is
nonnegative on every support vector. This proves the general moment-averaging
step used by PSD/copositive rows, conditional on the matrix and support-vector
interpretation being correct.

`Erdos23/MCCutValidity.lean` proves the generic sufficient condition
`Erdos23.statewise_psd_cut_row_nonnegative`. It does not formalize the
package's actual claim: `mccuts.py` says the rows are valid for blow-ups of
vertex-minimal counterexamples. The stronger statewise PSD premise is false
for the stored data: state 0, type A has a negative diagonal entry, verified
exactly as a rationalization of the stored binary float. The intended
blow-up argument remains unverified because the producer and `A`/`B` basis
semantics are absent.

`Erdos23/IndependentSampling.lean` proves
`Erdos23.finite_product_expectation_factorizes`, the exact rational identity
that expectations factor across independent finite coordinate blocks. This
formalizes the finite-product probability step behind disjoint-root rows; the
continuous graphon integral version and its measurability conditions are not
yet encoded.
It also proves `Erdos23.finite_iid_tuple_weight_permutation` and
`Erdos23.finite_iid_expectation_permutation_invariant`: product-weighted
finite vertex samples and their expectations are invariant under reordering
sample positions. Probability semantics additionally requires nonnegative
normalized vertex weights. This is the symmetry input for averaging over the
ordered partitions used in the recovered `loc8`/`loc6` count tables; the
actual count-to-sample identity remains a separate obligation.
`Erdos23.finite_iid_split_expectation_factorizes` now states the same
factorization directly for one iid sample indexed by a disjoint union of two
coordinate sets. This closes the finite sample-space algebra step for a fixed
split; it does not identify the 70 stored `loc8` partitions with that sample
formula or handle graphon edge sampling.

`Erdos23/Loc6Sampling.lean` now formalizes the six-set plus complementary
matching sample space (630 outcomes), unique six-root type classification,
and the exact expectation of each grouped scalar row under arbitrary
normalized finite vertex weights. It explicitly allows repeated sampled
vertices, so no asymptotic or distinct-sample approximation is used.
`Erdos23/FlagSampling.lean` proves that the expectation of a finite
flag-pair quadratic score over iid vertex samples equals an average of
squares, and combines this with the loc6 expectation identity to prove
nonnegativity of the correctly averaged abstract localized quadratic score
whenever the edge density is in the band. An individual sampled graph's
flag-pair matrix need not be positive semidefinite. The argument is finite
and rational.

These theorems close the finite weighted-sampling and abstract PSD steps.
`Erdos23/Loc6Alignment.lean` imports the ten coordinate permutations for
the loc6 blocks and Lean verifies each is a bijection of the stated block
dimension. It now also imports the ten reconstructed root rows and canonical
flag-code lists. Lean checks the dimensions, distinctness, mask lengths and
bit bounds for every code. A kernel-checked finite enumeration proves that
the root rows are simple triangle-free graphs and that each stored flag
catalog is exactly the set of all triangle-free codes canonical under
extension-vertex permutations. It also formalizes the finite count 630.
Lean does not yet prove that the supplied permutations align every stored
matrix entry with the abstract flag-pair entry. The independent exact
replayer checks that entrywise identity.
The continuous graphon model and its measure-theoretic
sampling identity also remain open.

`Erdos23/LocalizedGram.lean` extends this to matrices. It proves exact
entrywise factorization for independent root and edge samples, then proves
that lower and upper localized Gram matrices are positive semidefinite when
the edge localizer has nonnegative mean. This is the finite algebraic core of
the `(e_ab - lo)` / `(hi - e_ab)` argument in `fa10/locblocks.py`.
`Erdos23.localized_slemma_gram_psd` proves the corresponding second-order
matrix statement for two independent edge samples with factor
`(e₁ - lo)(hi - e₂)`. The remaining bridge is to show that every stored
`M_b(t)` block equals the two product-weight flag-extension formula.
`Erdos23.independent_flag_localized_pair_entry_eq_gram` and
`Erdos23.independent_flag_localized_pair_psd` formalize its abstract
factorization with root-dependent extension weights. Probability semantics
additionally requires those weights to be normalized and nonnegative.
The remaining bridge is the combinatorial identification of those formulas
with every stored `M_b(t)` block and the passage through the continuous
graphon model; the recovered data replayers establish entry counts but not
that full semantic identification.

The independent `verify_loc8_block_semantics.py` replay checks all 48 blocks
and 40,207,880 matrix entries against reconstruction over the 410 order-eight
graph types. It enumerates 1,976,832 labeled embedding-partitions. For every
block it decodes each distinct stored binary64 value to its exact dyadic
rational and verifies that the exact nearest scaled integer matches the
reconstructed count. The maximum exact scaled error is
`86625/70368744177664 < 2^-28` (block 38). For the empty-root block, the
exact error is `525/4503599627370496`, with seven four-vertex flags, 20,090
matrix entries, and denominator 70. This validates the finite stored count
tables with an exact rounding bound; it does not prove the separate
count-to-graphon-expectation identity in Lean.

Lean now also verifies a complete 16-by-16 row in the four-vertex empty-root
loc6 block: for the empty six-vertex graph, all 720 label orders produce the
empty flag twice, so only coordinate `(0,0)` has count 720. The theorem proves
the closed form for every entry and matches the row to the stored integer
table. Lean also proves uniformly that every four-bit root-neighborhood
mask lies below 16. For every six-vertex representative, Lean now proves
the sum of the full 16-by-16 matrix equals the number of valid label orders
whose first four vertices induce the selected empty root. Matching the generic
matrix-sum identity to the stored total is now done for the first seven
representatives. For the second representative (the one-edge graph),
Lean verifies the first eight matrix rows (`i=0,…,7`, 128 cells) against
the stored table by `decide +kernel` on the exact permutation sums. A separate
structural module proves that the one-edge representative has only singleton
root masks, that the two extension masks cannot both be nonzero, and that
the remaining rows contain only zero cells except `(8,0)=48`. These results
complete the entrywise verification of this representative's 16-by-16 matrix;
its total 432 is also matched to the number of valid permutations. For IDs 23–37, Lean proves there
is no independent four-set and hence checks all 256 zero cells for each root.
Thus 17 of 38 root matrices in this block are fully verified entrywise; 21
root matrices remain incomplete at this point in the chronology.

For the third stored six-vertex representative, Lean checks that its graph is
modeled by a three-vertex path plus three isolated vertices and that it has
exactly six independent four-sets. Exactly 288 of the 720 label permutations
have an empty four-vertex root; this mass matches the sum of the stored
matrix and, by the generic cell-partition identity, the sum of its 256 exact
entries. A structural mask classifier proves that only 24 matrix cells can
be nonzero: the center contributes a one-bit/two-bit mask paired with zero,
or the two extensions have the same singleton mask. Lean checks all 24
candidate entries against the stored table and proves the other entries zero.
Thus this matrix is now fully verified entrywise, raising coverage to 18/38;
20 root matrices remain incomplete. The successful proof factors out the
expensive finite mask check into `Loc6FourEmptyRootGraph2Support.lean` and
reuses it for the matrix proof.

For the fourth stored representative, Lean checks that its six-vertex graph
is a three-leaf star plus two isolated vertices. Its empty four-sets are the
five four-subsets avoiding the star center, giving exactly 240 valid label
orders; the stored matrix sum is also 240 and agrees with the generic
permutation-mass identity. A structural mask check proves that in every
empty-root ordering one extension has mask zero and the other has a mask of
size two or three. This leaves 20 candidate matrix cells; Lean checks them
against the table and proves all other entries zero. The matrix is fully
verified entrywise, bringing the block to 19 of 38 complete matrices, with 19
still incomplete. The structural check is isolated in
`Loc6FourEmptyRootGraph3Support.lean`.

For the fifth stored representative, Lean checks the four-leaf star plus one
isolated vertex. Its five empty four-sets yield 240 valid label orders, equal
to both the stored matrix sum and the generic exact permutation mass. The
structural classifier restricts one extension mask to zero and the center's
mask to size three or four, leaving ten candidate cells. Lean verifies these
against the stored table and proves all other cells zero. This raises the
entrywise coverage to 20 of 38 matrices, with 18 remaining. The classifier is
formalized in `Loc6FourEmptyRootGraph4Support.lean`.

For the sixth stored representative, Lean checks the six-vertex star. Its
five independent four-sets yield 240 valid label orders, matching both the
stored table sum and the exact matrix sum. The structural classifier shows
that the only possible cells are `(0,15)` and `(15,0)`; Lean checks those
entries and proves the other 254 zero. The entrywise coverage is now 21 of 38
matrices, with 17 incomplete. See
`Loc6FourEmptyRootGraph5Support.lean` for the mask classification.

For the seventh representative, the graph is two disjoint edges plus two
isolated vertices. Lean verifies that it has four independent four-sets,
giving an exact empty-root permutation mass of 192; the stored matrix sum is
also 192 and agrees with the generic cell-partition identity. A root-position
permutation acts bijectively on the 720 label orders and permutes the four-bit
neighborhood masks. This proves that all 12 candidate cells, which are ordered
pairs of distinct singleton masks, have the same count. Since all other cells
are structurally zero and the total mass is 192, each candidate cell has count
16. Lean independently checks the stored table has exactly those 12 entries
equal to 16 and all others zero. Thus the seventh matrix is now fully
verified, bringing coverage to 22 of 38 matrices, with 16 remaining.

The loc6 data replayers now use the same exact dyadic checks. All ten shared
matrix blocks (42,142 entries across 38 order-six types) match the reconstructed
counts; their maximum exact scaled error is
`495/1125899906842624 < 2^-36`. Across all seven density bands and all three
`ll`/`hh`/`lh` scalar tables, the maximum exact error from the reconstructed
rational formula is `1571/19703248369745920000 < 2^-48`. This checks finite
stored values, not their Lean semantics or any PSD/band-exclusion claim.
`Erdos23/Loc6Scalar.lean` formalizes the sampling interface for the
`loc6` scalar replayer: six-subsets of `Fin 10`, their four complementary
vertices in increasing order, the three complementary perfect matchings, and
the two simple-graph edge indicators selected by each matching. It proves
that each indicator equals one exactly when the corresponding graph edge is
present. It also proves exact finite-average identities for the replayer's
`C`, `E`, and `P` combinations: `ll` is the mean of
`(x-lo)(y-lo)`, `hh` the mean of `(x-hi)(y-hi)`, and `lh` the symmetrized
mean of `(x-lo)(hi-y)` and `(y-lo)(hi-x)`. The theorem applies to any finite
outcome type and a symbolic denominator. Lean also proves the outcome type
`{s : Finset (Fin 10) // s.card = 6} × Fin 3` has cardinality 630 and its `C`
count is 630. Identifying the three `Fin 3` labels with the script's explicit
matchings is now Lean-verified: `loc6MatchingPartner` represents `01|23`,
`02|13`, and `03|12`, and the formalization proves these are fixed-point-free
involutions, pairwise distinct, and exhaustive among all fixed-point-free
involutions of `Fin 4`. Lean also proves the complement of each six-subset has
four vertices and gives its unique increasing `Fin 4` indexing, matching the
script's sorted `rest` tuple. This matches the script's `PAIRINGS` labels. Lean also proves the grouping by induced graph type below. Matching the stored tables inside Lean and proving graphon/event semantics remain open.

`Erdos23/Loc6RootTypes.lean` encodes the 38 order-six root representatives
transcribed from `k6mats.pkl` and proves each decoded graph is triangle-free.
Lean now also proves that the table has exactly 38 rows, each row has six
entries, and every entry is below 64, so the six-bit adjacency decoding is
within the declared range. An independent restricted-load comparison matches
all 38 Lean rows exactly to `k6mats.pkl` (SHA-256
`9e026c5c674864b66f492c940b8f5e7918e666d9874534fc3b127ffff6b5f18f`). These
checks validate the encoding and the graph property of each listed
representative. Lean also proves the 38 listed graphs are pairwise
nonisomorphic. The certificate uses an isomorphism-invariant signature made
from the degree-count profile and the sum of degree products over ordered
adjacent pairs; both components are proved invariant under graph isomorphism,
and Lean checks the 38 finite signatures pairwise distinct. The classification is now exhaustive.
`Erdos23/Loc6RootOrbit.lean` counts 5,789 triangle-free labeled masks in
32 blocks of 1,024 and proves decoding after encoding for every symmetric
loopless Boolean adjacency matrix. Orbit-stabilizer and disjointness give
the same total for the union of the 38 matrix orbits.
`Erdos23/Loc6Coverage.lean` proves the encoding bijective onto the valid
masks and proves unique classification of every triangle-free graph on
`Fin 6`. This also covers each induced six-subset of a triangle-free graph
on `Fin 10`. Grouping the 630 outcomes by the induced root preserves the
total and gives the three scalar formulas with common denominator 630,
including groups of size zero.

[Additional proofs and limits](MULTI_ANGLE_2026-12-12.md) include
`LevelCut.lean`, `WagnerLevels.lean`, `RadiusTwo.lean`, `BranchCuts.lean` and
`TwinCenters.lean`. `Radial.lean`, `MixedRadial.lean` and `ConsecutiveDepth.lean` handle one or two consecutive depths across a common center for equal-depth endpoints within each pair. These files give two sufficient maximum-cut conditions, a
counterexample to universal common levels, and one- and two-center weighted
load inequalities. The two-center theorem allows arbitrary branch counts
and both directions of cross-center demand. It assumes the stated loads.
The general LP-Q and deletion bounds remain unproved here.

`Erdos23/LevelCutScalarObstruction.lean` adds a smaller abstract obstruction:
on an 8-cycle, no integer height function can change by at most one on every
cycle edge while separating both opposite pairs `(0,4)` and `(2,6)` by at
least four. This explains why pairwise graph distance at least four alone
does not supply the single scalar height function required by `LevelCut`.
It is a limitation of that direct reduction, not a counterexample to the
original conjecture; maximum-cut constraints on actual demand pairs may add
structure beyond these metric inequalities.

`Erdos23/CutProbability.lean` checks that the package's same-side and
different-side probabilities sum to one and lie in `[0,1]` when the input
cut probability lies in `[0,1]`.

`Erdos23/RandomizedCut.lean` proves two finite averaging lemmas:

- `Erdos23.exists_cost_le_finite_average`: for any probability distribution
  on a finite outcome set, some outcome has cost no greater than its expected
  cost.
- `Erdos23.exists_cut_with_cost_le_edge_bounds`: if each edge's expected
  uncut cost is at most a prescribed bound, some sampled cut has total uncut
  cost at most the sum of those bounds. Identifying the package's concrete
  edge costs and probability model with this theorem remains a separate
  obligation.

`Erdos23/GammaBridge.lean` proves
`Erdos23.cardinal_le_n_sq_div_25_of_gamma_bound`: for a finite collection of
pairs whose distances are all at least four, a bound
`Σ (d + 1)² ≤ N²` implies that the number of pairs is at most `N² / 25`.
This formalizes the final numerical implication from the proposed Γ bound to
the target scale. The graph-theoretic identification with the maximum-cut
uncut-edge set is proved by the later `SimpleGraphCut.lean` results; the
universal Γ estimate remains open. The implications proved here run from LP-Q to the Γ bound and then to the deletion bound.

`Erdos23/LPQBridge.lean` formalizes the abstract finite LP-Q implication:

- `Erdos23.lpq_exact_dual_certificate_sound` proves exact rational weak
  duality for LP-Q with cut constraints and unit upper bounds.
- `Erdos23.lpq_real_dual_certificate_sound` extends weak duality to arbitrary
  real feasible demand vectors, and
  `Erdos23.lpq_rational_dual_certificate_sound_for_real_primal` proves that an
  exact rational dual certificate bounds every real feasible primal vector
  when the LP data are rational. This closes the rational-certificate versus
  real-primal soundness gap at the abstract finite LP level.
- `Erdos23.atlas_order6_two_pair_certificate_bound` instantiates that bridge
  with an actual order-six Graph Atlas certificate: two demand weights 25,
  one cut row of capacity 1 with multiplier 25, and no upper-bound
  multipliers, giving the exact objective bound 25 for real demands. The
  Lean example computes the `{5}` boundary and pair separation from the
  listed edge/pair data. The independent certificate checker also verifies
  all 32 cut rows. The edge list is now
  reconstructed as `atlas6Graph`; Lean verifies its explicit bipartition in
  `atlas6Graph_edges_cross_side` and its triangle-freeness in
  `atlas6Graph_triangle_free`. Its actual undirected edgeFinset is proved
  equal to the five explicit unordered edges, and its cardinality is checked
  to be five. `atlas6Graph_eligible_pair_list_complete` proves that the only
  increasing same-side vertex pairs at distance at least four are `(1,5)` and
  `(2,5)`; `atlas6CertificatePairs_eq_eligiblePairs` identifies these exactly
  with the LP certificate's two demands.
  `atlas6Graph_lpq_weighted_bound` formulates feasibility directly over all
  vertex subsets of this graph, computes cut capacities from its actual
  undirected edgeFinset, and proves the weighted objective is at most 25. The
  proof uses the `{5}` cut of capacity one, which separates both eligible
  pairs, and their formally verified distance-four weights. This is an
  end-to-end certificate for this finite graph, not a universal LP-Q result.
- `Erdos23.atlas_order6_full_lp_certificate_bound` formalizes the complete
  32-cut finite LP instance: it computes every cut capacity from the listed
  six-vertex edge set and binary mask convention, then applies the exact dual
  vector supported at mask 16. The listed demands are now formally proved to
  be exactly all graph-defined eligible same-side pairs at distance at least
  four for this example.
- `Erdos23.lpq_indicator_feasible_of_cut_bounds` proves that a zero-one demand
  vector supported on eligible pairs is feasible when its separated mass is
  at most each cut capacity.
- `Erdos23.lpq_universal_bound_controls_selected_weight` proves that an
  objective bound holding for every feasible vector also bounds the weighted
  sum on such a selected demand set. Its graph-specific use is completed by
  the maximum-cut feasibility result below.
- `Erdos23.lpq_extend_feasible_by_zero` proves that a feasible demand on a
  subset of eligible pairs extends by zero to the full candidate set without
  changing any cut sum.

`Erdos23/AssignmentMatrix.lean` formalizes the exact rational entry formula
used by `fa/solve_fa.py:umat`:

- `Erdos23.assignment_same_side_entry_range` proves each entry is in `[0,1]`
  for fractional labels in `[0,1]`.
- `Erdos23.assignment_same_side_deterministic` proves that binary labels
  reduce the entry exactly to the same-side indicator.
- `Erdos23.independent_binary_pair_weights_sum` checks that the four exact
  rational outcome weights sum to one.
- `Erdos23.independent_binary_pair_weight_nonneg` proves every outcome mass
  is nonnegative when both Bernoulli parameters lie in `[0,1]`.
- `Erdos23.independent_binary_pair_same_side_expectation` checks that the
  expected same-side indicator under those weights is exactly the `umat`
  formula.

This checks the meaning of each `umat` entry, but not the optimizer's
approximate search or the full flag-algebra rows built from stored arrays.

`Erdos23/IntegralRounding.lean` proves the exact arithmetic closure used by
finite blow-up arguments: `Erdos23.integral_bound_rounds_down` and
`Erdos23.blowup_error_rounds_down` show that an integer bipartization number
bounded by an integer target plus an error strictly below one must be at most
the target. This verifies the rounding mechanism independently of any
particular numerical certificate.

`Erdos23/DeletionLift.lean` proves `Erdos23.deletion_lift_preserves_total_mass`:
any finite deletion matrix whose columns sum to one preserves the total mass
of a lifted state distribution. The bundled cache has a separate exact-count
normalization replay; that replay does not establish the cache's graph labels.

`Erdos23/K8Normalization.lean` proves that if the recovered K8 `Aa` counts
sum to 90 across all root types for each graph state, the per-root masses used
by `lp10.py` sum to one. The data replay checks this exact-integer aggregate on
all 12,172 states and 410 root types. That normalization replay alone does not
verify the semantic labeling; a separate independent table reconstruction
checks K8 `Aa`/`Ae`/`Mem` semantics, as documented in
`PACKAGE_FORMALIZATION_AUDIT.md`.

`Erdos23/BlockNormalization.lean` proves the same denominator argument for
arbitrary finite rational block data. The K0/K2/K4/K6 replay reconstructs
integer numerators on denominators 252, 3150, 4200, and 1260, respectively,
and checks aggregate mass one in all 12,172 states. A separate independent
reconstruction now verifies the full K0/K2/K4/K6 rooted-flag catalogs, `Mem`
orbit semantics, and every `Aa` row; see `PACKAGE_FORMALIZATION_AUDIT.md`.

`Erdos23/CutGeometry.lean` formalizes three elementary parts of the proposed
maximum-cut-to-Γ route:

- `Erdos23.crossingWalk_same_side_iff_even`: a walk consisting only of cut
  edges has endpoints on the same side exactly when its length is even.
- `Erdos23.trianglefree_edge_no_common_neighbor`: in a triangle-free graph,
  the endpoints of an edge have no common neighbor.
- `Erdos23.even_positive_ne_two_ge_four`: a positive even natural number
  other than two is at least four.

The same file now proves the maximum-cut bridge for a finite symmetric,
loopless, triangle-free edge relation:

- `Erdos23.cut_uncut_count_sum` partitions every listed edge into cut and
  uncut classes, and `Erdos23.maximum_cut_minimizes_uncut_count` proves that a
  maximum cut leaves the fewest edges uncut. This is the counting identity
  underlying `β(G) = e(G) - MaxCut(G)`.
- `Erdos23.cutCount_strict_after_boundary_flip` proves that flipping a vertex
  set strictly improves the cut if all boundary edges were uncut and the
  boundary is nonempty.
- `Erdos23.maximum_cut_uncut_boundary_le_cut_boundary` proves for every vertex
  set that uncut edges crossing its boundary are no more numerous than cut
  edges crossing it. This is precisely the LP-Q cut constraint for the
  maximum-cut demand vector supported on the graph's uncut edges.
- `Erdos23.maximum_cut_uncut_edge_preserves_crossing_reachability` applies
  this flip to the vertices reachable from a root by cut edges. Thus an
  uncut edge cannot leave that reachable set in a maximum cut.
- `Erdos23.trianglefree_uncut_crossing_walk_length_ge_four` proves every
  cut-edge walk between the endpoints of an uncut edge has length at least
  four, using parity and excluding lengths zero and two.
- `Erdos23.maximum_cut_trianglefree_uncut_edge_has_long_crossing_walk`
  combines existence and the universal lower bound for such walks.

This closes the maximum-cut connectivity/parity/short-path part of the Γ
route in the finite directed-edge encoding. The next section transfers these
facts to actual `SimpleGraph` edges and graph distance. The universal
`Γ ≤ N²` estimate remains open.

`Erdos23/SimpleGraphCut.lean` now supplies the standard finite simple-graph
interface:

- `Erdos23.directed_cut_count_eq_two_mul_undirected` and
  `Erdos23.directed_uncut_count_eq_two_mul_undirected` relate oriented-pair
  counts to undirected edge counts by the exact factor of two.
- `Erdos23.exists_maximum_cut` proves a maximum cut exists for every finite
  simple graph.
- `Erdos23.maximum_cut_minimizes_undirected_uncut_edge_count` proves that
  maximum cuts minimize the uncut-edge count among all two-colorings.
- `Erdos23.exists_coloring_with_uncut_edges_subset_of_bipartizing_deletion`
  converts any bipartition of a graph after edge deletion into a coloring of
  the original graph whose uncut edges are among the deleted edges.
- `Erdos23.maximum_cut_uncut_count_le_bipartizing_deletion_card` proves that
  every bipartizing deletion set is at least as large as the maximum-cut
  uncut-edge set, and `Erdos23.exists_minimum_bipartizing_deletion_of_maximum_cut`
  proves that this lower bound is attained. Thus the max-cut expression for
  β(G) is exactly the minimum edge-deletion number.
- `Erdos23.maximum_cut_uncut_card_le_iff_bipartizing_deletion_bound` packages
  this equality as a direct equivalence for every real cardinality bound, so
  the β-bound and deletion-bound formulations can be used interchangeably in
  later Lean arguments.
- `Erdos23.uncut_edge_card_le_n_sq_div_25_of_gamma_bound` specializes the
  Γ-to-count implication to the undirected uncut-edge set of a graph.
- `Erdos23.delete_uncutSubgraph_eq_cutSubgraph` identifies deleting that edge
  set with the crossing-edge subgraph, and `Erdos23.cutSubgraph_isBipartite`
  proves the remainder is bipartite.
- `Erdos23.exists_bipartizing_deletion_of_gamma_bound` packages the steps as
  the original deletion formulation: under the Γ bound for a maximum cut,
  there is a bipartizing edge deletion set of size at most `N²/25`.
- `Erdos23.maximum_cut_uncut_edge_connected_in_cutSubgraph` upgrades the
  earlier abstract crossing-walk fact to an actual `SimpleGraph.Walk` in the
  cut subgraph. `Erdos23.shortestWalkLength` defines the minimum walk length
  for connected pairs, and
  `Erdos23.maximum_cut_uncut_edge_shortestWalkLength_ge_four` proves this
  actual graph distance is at least four for every uncut edge of a maximum
  cut in a triangle-free graph.
- `Erdos23.maximum_cut_cutSubgraphDistance_ge_four` packages that distance on
  undirected vertex pairs, so it can be summed over the graph's uncut edge set.
- `Erdos23.maximum_cut_undirected_boundary_constraint` transfers the LP-Q
  feasibility statement to standard undirected `SimpleGraph` edge counts.
  Thus the graph's uncut-edge indicator is now formally verified as an LP-Q
  feasible vector; the unrestricted LP-Q upper bound remains unproved.
- `Erdos23.uncutBoundary_edgeFinset_eq_filter` identifies the uncut graph
  edges separated by a vertex set with the corresponding filtered unordered
  edge set.
- `Erdos23.maximum_cut_uncut_indicator_lpq_feasible` proves feasibility on
  the full candidate set of same-side pairs at distance at least four in the
  maximum-cut subgraph. It uses zero extension from the uncut graph edges.
- `Erdos23.eligible_indicator_weighted_objective_eq_sum` proves that the
  LP-Q weighted objective of a zero-one demand vector supported on eligible
  pairs equals the weight sum over that support. With
  `w(e) = (distance(e) + 1)^2`, this identifies the maximum-cut uncut-edge
  demand objective with the graph's Γ sum.
- `Erdos23.exists_bipartizing_deletion_of_cutSubgraphGamma_bound` states the
  direct conditional theorem: if the Γ sum of these actual distances is at
  most `N²`, deleting the uncut edges leaves a bipartite graph using at most
  `N²/25` edges.
- `Erdos23.exists_bipartizing_deletion_of_lpq_bound` proves the full
  conditional reduction from a universal LP-Q objective bound on these
  candidate pairs to the Erdős #23 conclusion. Thus the remaining LP-Q route
  gap is the universal optimization inequality itself, not the embedding of
  the graph's maximum-cut demand vector.

Thus the simple-graph counting interface and the conditional Γ-to-
bipartization implication are now Lean-checked. The missing central claim is
the universal Γ estimate for graph-defined distances. The `loc8` and `loc6`
flag-block matrices and the `loc6` scalar coefficient tables have now been
independently reconstructed from finite graph counts. They still have not
been connected to the Γ sum, and exact density-band solver certificates
remain absent.

Finite exact enumeration has now checked the Γ inequality for every
triangle-free graph through order seven using the complete Graph Atlas, for
every order-eight graph using the exhaustive K8 root list, for every
order-nine graph using the exhaustive K7 row list, and for every order-ten
graph using the exhaustive `states10.pkl` list. The latter lists are checked
by vertex-extension enumeration. These computations are reproducible but are
not an all-order proof.

The LP-Q objective has also been solved and certified for every connected
bipartite Graph Atlas representative through order seven. The solver's dual
multipliers were converted to rational numbers and checked against every pair
cover inequality and the exact dual objective in
`workspace/erdos23_run/audit/verify_lpq_graph_atlas_certificates.py`; all 72
graphs have certificates with bound at most `n²`, and equality occurs. This
verifies only the finite Atlas range and does not prove the universal LP-Q
bound.

The same exact dual audit now covers all 182 connected bipartite graphs among
the 410 exhaustive K8 triangle-free roots. The certificate generator is
`workspace/erdos23_run/audit/verify_lpq_k8.py`; the independent checker
`verify_lpq_k8_certificates.py` verifies the K8 root hash and completeness
record, reconstructs all eligible pairs and 128 cut constraints per graph,
and checks every dual inequality and objective using rational arithmetic.
All certificates pass, with maximum upper bound 50 against target 64. This is
an order-eight finite result only.

The order-nine audit covers all 730 connected bipartite representatives among
the 1,897 exhaustive triangle-free order-nine states. The independent checker
`workspace/erdos23_run/audit/verify_lpq_k7_order9_certificates.py` verifies the
state-completeness record and checks every exact dual covering inequality and
objective over the 256 cuts. All bounds are at most 81, with equality in this
finite range. The order-ten audit similarly covers all 4,032 connected
bipartite representatives among the 12,172 exhaustive order-ten states;
`verify_lpq_order10_certificates.py` checks every rational dual inequality
over all 512 cuts, and every bound is at most 100, with equality. The recorded
outputs are `workspace/erdos23_run/audit/lpq_k7_order9_certificate_check.json`
and `lpq_order10_certificate_check.json`. These exact finite checks do not
establish the universal LP-Q bound.

`Erdos23/StructuralBounds.lean` also proves
`Erdos23.inductiveC4Bound_strictly_below_efps`: throughout the exact rational
density interval `[2486/10000, 3197/10000]`, the inductive four-cycle upper
bound is strictly below the EFPS upper bound. The proof uses a rationally
centered square bound and exact real arithmetic; it replaces the source
repository's floating-point grid scan for this particular comparison. It is
a checked structural inequality, not a bound on the target bipartization
quantity and not a proof of Erdős #23. Its Lean axiom report contains only
Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

Lean's `#print axioms` reports only `propext`, `Classical.choice`, and
`Quot.sound` for each declaration. There are no custom axioms, `sorry`, or
admitted goals.


## Exact weighted P7 LP diagnostic (2026-12-12)

Added `Erdos23.lpq_weighted_dual_certificate_sound`, weak duality for a
finite LP with arbitrary per-variable upper bounds and general row
coefficients. For the weighted P7 diagnostic with class masses
`(8,24,21,23,23,16,9)`, Lean verifies the exhaustive list of four
same-side endpoint pairs at distance at least four, and derives the four
squared-distance weights, endpoint-product caps, and six consecutive-edge
capacities from their definitions. The exact dual certificate gives 13,803;
the feasible aggregate vector `(115,72,224,72)` attains that value. Thus the
aggregate edge-cut/endpoint relaxation has exact optimum 13,803.

This does not certify the optimum of the full clone-level LP-Q: the displayed
primal vector is only checked against the aggregate relaxation's constraints.
The certificate remains a finite diagnostic and does not prove a uniform
weighted-tree inequality. The root file checks the declarations with
`#print axioms`.

The generic theorem `aggregate_fiber_demands_cut_feasible` formalizes the
aggregation of unit-bounded clone-pair variables into base-pair demands and
transfers cut constraints when separation is constant on each fiber. The P7
clone fibers are finite sets of actual class-clone indices; Lean proves their
cardinalities equal the endpoint mass products. Its specialization
`path7_clone_prefix_lp_bound` applies the exact relaxation certificate to six
prefix-cut constraints. The explicit complete-bipartite blow-up edge set is
now defined in Lean, and `path7_prefix_cut_capacity_eq` proves each prefix
boundary has exactly the product capacity of its adjacent clone classes.
`path7_demand_crosses_prefix` identifies which aggregate demands cross each
prefix. Together these yield `path7_full_clone_lpq_bound`: every feasible
full clone-level LP-Q demand on this specific P7 blow-up has objective at most
+13,803. This closes the finite P7 modeling gap. It remains a finite instance,
not a universal tree or graph inequality.

## Verified first-moment to Γ bridge (2026-12-12)

`Erdos23.gamma_weighted_le_n_sq_of_distance_moment` proves the exact arithmetic implication: for nonnegative demands with integral distances `1 ≤ d ≤ N−1`, a first-moment bound `Σ d x ≤ N−1` implies `Σ (d+1)² x ≤ N²`. The pointwise inequality factors as `(N²d−(N−1)(d+1)²)=(N−1−d)((N−1)d−1) ≥ 0`. `Erdos23.cut_family_unit_capacity_bounds_distance_moment` formally sums a finite family of unit-capacity cut constraints to derive the first-moment bound when distance counts separating cuts. Their composition is `Erdos23.gamma_bound_of_unit_cut_family`. For trees, `Erdos23.tree_edge_cut_family_distance_eq_dist` now packages all actual edge-component cuts into a finite family and proves their separation count equals graph distance. The component boundary singleton theorem supplies the required unit capacity from LP-Q. This is only a tree-specialized bridge: a general bipartite graph need not be a tree, and choosing a spanning tree does not make its fundamental cuts have boundary one in the original graph. An attempted higher-level Lean composition timed out at the configured heartbeat limit and was removed; the full `lake build Erdos23` then succeeded. No tree-to-general-graph reduction has been proved, and the universal LP-Q inequality remains open.

## Two-cut-moment square-weight bridge (2026-12-13)

`Erdos23.weighted_shifted_square_bound_of_two_cut_moments` formalizes a
separate arithmetic route useful for a unicyclic bipartite base graph. If each
eligible distance decomposes as `d=t+r`, with `1≤d≤b+k`, `k≥3`, and two
finite cut families give `Σ t x≤b` and `Σ r x≤2k`, then the weighted objective
is at most `(b+2k)²`. The proof uses the pointwise bound
`(d+1)²≤(b+k+3)d≤(b+2k)d`. This avoids forcing the combined first moment down
to `N−1`; for an even cycle with `2k` edges and `b` bridges, it matches the
separate bridge and half-cycle cut budgets. The more general
`cut_finset_capacity_bounds_distance_moment` proves that arbitrary capacities
on a finite cut family bound the first moment of its separation-count
distance. Their composition is
`weighted_shifted_square_bound_of_two_cut_families`: two cut families with
total capacities at most `b` and `2k`, respectively, imply the square-weight
bound whenever the sum of their separation counts lies in `[1,b+k]`. The
graph-theoretic step that chooses these two cut families for an actual
unicyclic graph and proves the distance decomposition and diameter bound has
not yet been formalized; this remains a bridge lemma, not an LP-Q proof for
all unicyclic graphs.

## Scope and limitations

These are general algebra, probability, copositivity, certificate-soundness, and Γ-to-count steps. They do not
provide all package-specific exact rows and weights, verify all computed
scores or all data, formalize the unrestricted LP-Q optimization bound, or
prove Erdős Problem #23. The package-by-package findings and missing artifacts are in
[`PACKAGE_FORMALIZATION_AUDIT.md`](PACKAGE_FORMALIZATION_AUDIT.md).

## Priority and input-state checkpoint (2026-12-14)

The current root file has 714 `#print axioms` checks. A recent whole-project
audit recorded only Lean's standard dependencies and no custom axioms; this
does not certify the package's floating-point optimization or its universal
reduction. A trial direct comparison of all 9,728 block-0 localization counts
in one `decide` theorem was stopped after exceeding roughly 1.1 GB resident
memory and 155 seconds of CPU without producing a result. It is a peripheral
data-transport obligation and should be revisited in smaller pieces only after
the main missing proof inputs are addressed.

The package snapshot audit was corrected: both recovered `snaps/start.pkl`
copies are identical 3,313,960-byte LP warm starts, not placeholders. The
restricted-load metadata records a positive score and approximate floating-
point vectors, with no exact dual certificate; the logs directories are empty
and no results archive is present. Details and exact hashes are in the package
audit. The highest-impact open obligations remain an exact certificate for
each density-band exclusion, validity/completeness of the generated rows and
cuts, and the analytic/all-order bridge to the conjecture.

Blocks 0–9 now have exact Lean count semantics for all 38 order-six
roots: block 0's 38 16×16 matrices and block 1's 38 12×12 matrices are each
matched by per-root kernel reductions to independently reconstructed integer
tables; block 9's 38 3×3 matrices were already proved in
`Loc6EmptyBlock.lean`. The JSON-to-Lean export check matched 9,728 block-0
entries and 5,472 block-1 entries. Block 2 adds 38 exact 10×10 root matrices (3,800 entries), and block 3 adds
38 exact 9×9 root matrices (3,078 entries); both match the reconstruction
JSON and denominator 720. The blocks 4–6 add 38 exact root matrices each: 8×8 (2,432 entries), 7×7
(1,862 entries), and 9×9 (3,078 entries), respectively. They match their
reconstruction JSON and denominator 720. Block 7 adds 38 exact 15×15 root
matrices (8,550 entries), and block 8 adds 38 exact 10×10 root matrices
(3,800 entries); both have denominator 180 and row-by-row kernel proofs. The
latest direct `lake env lean Erdos23.lean` check passed. A fresh root audit
matched all 714 commands: 702 depend only on `propext`/`Classical.choice`/
`Quot.sound`, 12 have no axiom dependencies, and none have custom
dependencies. Raw pickle float extraction and rounding remain external
Python evidence.

## Reproduce

From this directory, run `lake build Erdos23`.

## Tree cut LP-Q closure (2026-12-13)

`Erdos23.tree_component_cut_lpq_gamma_bound` proves the Γ bound for
nonnegative distance-at-least-four demands on a finite tree when each tree-edge
component cut has load at most one. The stronger
`Erdos23.tree_all_cut_lpq_gamma_bound` starts from the full family of
vertex-set cut constraints, with capacities equal to the actual graph
boundaries, and derives those unit loads from
`tree_edge_component_boundary_eq_singleton`. The Lean demand type currently uses ordered endpoint pairs. This covers the symmetrically split form of the usual unordered pair variables, but the representation conversion is not yet formalized. The eligible family includes every pair at distance at least four; the triangle-free maximum-cut application uses the same-side subfamily. This is a tree-only LP-Q result. It does not extend to a general bipartite graph by choosing a
spanning tree, because the resulting tree component cuts may have larger
boundary in the original graph.

The theorem assumes at least two vertices to use the general Γ moment lemma.
The finite-tree argument and the all-cut extraction are Lean checked; it is
not a proof of the unrestricted LP-Q inequality or of Erdős #23.

Toolchain: Lean 4.36.0. Mathlib dependency is pinned to `v4.36.0` in
`lakefile.lean` and `lake-manifest.json`.

## Rooted-row finite soundness (2026-12-13)

`Erdos23/K8Normalization.lean` now proves the sample-space counts
`Fintype.card (Fin 7 ↪ Fin 9) = 181440` and
`Fintype.card (Fin 2 ↪ Fin 10) = 90`.

`Erdos23/FlagRowSoundness.lean` proves that, in a finite graph, any
sample-dependent cut has at least the maximum-cut uncut-edge count. Restricting
a nonnegative sample distribution to any event therefore gives
`eventCost ≥ β(G) * eventMass`. Its density-normalized form proves
`monoDensity ≥ betaDensity * rootMass` after division by any common positive
sample-space denominator. The theorem covers the finite combinatorial
row-soundness step for a root-defined cut. It does not yet identify the stored
K7/K8 arrays with this abstract formula or establish the graphon limiting
argument; exact table-to-enumeration checks remain in
`PACKAGE_FORMALIZATION_AUDIT.md`.

## Iid marginal consistency (2026-12-13)

`Erdos23/IndependentSampling.lean` now proves that the total product weight
of all `Fin n` samples is `(∑ v, vertexWeight v)^n`. Under normalized vertex
weights, the expectation of any statistic on one coordinate block is unchanged
when an independent finite block is added to the sample. The module also
proves the fixed-coordinate deletion identity, its average over all omitted
coordinates, and the induced-pattern likelihood form for a finite vertex
probability space / edge kernel. These are the finite iid sampling consistency
identities. Still open are the exact identification of the package's
`c5lift_cache.npz` row labels with the quotient classes and the
measure-theoretic graphon extension.

`Erdos23/DeletionTransition.lean` now defines the induced graph after deleting
one labeled vertex and the exact transition mass of each supplied class label.
It constructs the finite quotient by graph isomorphism and proves that the
unlabelled transition coefficient is the exact deletion multiplicity divided
by the vertex count, lies in `[0,1]`, and at order ten is exactly an integer
count divided by 10. It also proves source-representative invariance and
defines the deletion matrix directly on unlabelled graph classes. The
matrix also preserves the total mass of every finite source distribution.
The remaining cache bridge is specific and finite: certify that the cache's row
and column indices correspond bijectively to the relevant quotient classes,
and that each stored coefficient equals the corresponding deletion count.
The existing Python audit supplies substantial independent evidence: it
checks all 24,149 independent-neighborhood extensions of the complete K8 list,
confirms all 1,897 recovered rows are pairwise nonisomorphic and hit, and
replays their deletion profiles. This is not yet a Lean proof of the finite
certificate checker. In addition, a portable JSON certificate now records
each of the 121,720 deletion-to-row isomorphisms and all 94,703 exact cache
entries. An independent checker with no `canon.py`/pickle/NumPy dependency
verified every witness and entry. Formalizing that checker in Lean is the
next concrete obligation.
The finite unlabelled induced-pattern density now also satisfies the same
deletion consistency identity under a finite vertex distribution and edge
kernel. Extending this finite kernel argument to general measurable graphons
and proving the package's remaining numeric/PSD claims still remain open.

## Portable deletion-transition certificate replay (2026-12-13)

The previous one-file Lean export of the 3.8 MB JSON certificate was rejected as a practical route: Lean elaboration exceeded default recursion/heartbeat limits and, with those limits disabled, a single import reached roughly 2.8 GB resident memory. This was an input-layout problem, not evidence against the certificate.

The exporter `workspace/erdos23_run/audit/export_lift_class_lean_chunks.py` now emits 96 chunks of 128 order-10 states, retaining the SHA-256 link to portable certificate `8641c2738e406e18d82094d8cf1a0bf70435240effa6654165e687a28951b891`. `Erdos23/LiftCertificateReplay.lean` checks graph masks, base-9 permutation witnesses, induced-deletion isomorphisms, and exact sparse cache counts using kernel `decide` (not `native_decide`).

Chunks 000 and 001 have been Lean-built. They cover 256 of 12,172 source columns, all 2,560 corresponding vertex deletions, their graph validity, and every nonzero cache entry in those columns. `#print axioms` was run on all 48 batch theorems; every one reports that it does not depend on any axioms. Peak process memory for the first 128-column replay was about 700 MB and compile time about 93 seconds. The remaining 94 chunks are generated but not yet Lean-checked. This is a genuine partial replay, not yet validation of the complete cache.

The Lean replay checks the certificate's represented data. The JSON-to-Lean export procedure and source-file hashes remain part of the external provenance chain; the cache class-index completeness/bijection and the package's all-order mathematical claims remain separate obligations.

Progress update after the initial replay entry: chunks 000--003 are now built (512/12,172 source states; 5,120 deletion witnesses; 3,002 sparse cache entries). `LiftCertificateAxiomAuditFirst4.lean` contains `#print axioms` for every replay theorem in these chunks, and the Lean output reports no axiom dependencies throughout. A second checker using `Nat.testBit` and the edge-neighborhood triangle criterion independently confirms the first 16 states of chunk 004; its only reported dependency is standard `propext`. The standalone portable-certificate checker was rerun and again matched all 121,720 witnesses and 94,703 cache entries. The other 92 Lean replay chunks remain unbuilt.

**Latest continuation (2026-12-13):** chunks 000--009 are now Lean-built: 1,280/12,172 source classes (10/96), 12,800 deletion witnesses and 8,030 cache entries. A fresh `#print axioms` audit covers all 240 replay theorems from these chunks: 240 are axiom-free, with zero unexpected dependencies. Each chunk has taken 101--121 seconds in the observed builds. The remaining 86 certificate chunks are still outstanding; the cache replay alone therefore remains a multi-hour check at current speed, before the other package formalization gaps.

**Continuation checkpoint (2026-12-13):** the resumable builder has passed chunks 010--012, extending the Lean replay through chunk 012. Cumulative coverage is now 13/96 chunks (1,664 source classes), 16,640 deletion witnesses, and 10,940 exact cache entries; the builder's log records 24/24 axiom-free theorems for each new chunk. Chunk 013 is currently running. The estimated remaining wall time is being updated from measured runtimes, which have varied from 131 to 161 seconds per chunk.

**Build queue update (2026-12-13):** chunks 000--016 are built and audited: 17/96 chunks, 2,176 source states, 21,760 deletions, and 15,054 cache entries. Each of the 408 replay theorems across these chunks passed the no-axiom audit. Chunk 017 is currently running in resumable builder session 91260; its live progress is recorded in `workspace/erdos23_run/audit/lift_certificate_replay_build.log`. Remaining: 79 chunks, plus non-cache package obligations.

**Queue continuation:** chunk 017 has now passed, bringing cumulative Lean-checked coverage to 18/96 chunks: 2,304 source states, 23,040 deletion witnesses, and 16,077 cache entries. Its 24 theorems are axiom-free. Chunk 018 is live. A finalizer script has been prepared to import all 96 replay modules and audit all 2,304 theorem declarations after the queue finishes.

**Latest queue state:** chunk 018 passed; the replay now covers 19/96 chunks (2,432 source states, 24,320 deletions, 17,086 cache entries). Chunk 019 is in progress; 77 chunks remain before the cache-table replay is complete.

**Queue update:** chunk 020 has passed. Cumulative coverage is 21/96 chunks (2,688 states, 26,880 deletions, 18,864 cache entries); the 24 theorems for the new chunk are axiom-free. Chunk 021 is now running, with 75 chunks remaining.

**Queue update:** chunk 021 has passed its Lean build and 24-theorem axiom audit. Coverage is 22/96 chunks (2,816 sources, 28,160 deletions, 19,743 cache entries). Chunk 022 is in progress; recent per-chunk times now range up to 189 seconds, so time estimates should be revised upward.

**Queue update:** chunk 022 passed all 24 axiom-free theorems. Coverage is 23/96 chunks (2,944 source states, 29,440 deletions, and 20,792 cache entries); chunk 023 is running. Recent build time rose to 226.5 seconds, so earlier remaining-time estimates are stale; the resumable log is authoritative.

**Current checkpoint:** chunks 000--034 (35/96 total) have passed, covering 4,480 source states, 44,800 deletions, and 32,863 cache entries. Chunk 035 is active. All completed chunks have 24/24 replay theorems axiom-free; recent runtimes are 209--303 seconds each. 61 chunks remain, and the package-level proof obligations listed above remain open.

**Latest checkpoint:** chunk 035 passed (263 s), bringing completed coverage to 36/96 chunks: 4,608 source classes, 46,080 deletion witnesses, 33,760 cache entries. Chunk 036 is currently running. Remaining 60 chunks at the recent 3.5--5 minute range are estimated at about 3.5--5 hours, plus final aggregate replay and the rest of the package audit.

**Latest continuation:** chunk 036 passed in 303.9 seconds, bringing coverage to 37/96 chunks (4,736 classes, 47,360 deletions); chunk 037 is active. Observed runtimes now reach about five minutes per chunk, so the remaining 59 chunks can require roughly five hours at that pace. All package-level non-cache obligations remain separate.

**Checkpoint:** chunk 038 passed (275.7 s); completed replay coverage is now 39/96 chunks: 4,992 source classes, 49,920 deletions, and 36,535 exact cache entries. Chunk 039 is active; 57 chunks remain.

**Queue progress:** chunk 039 passed in 239.8 seconds. Coverage is now 40/96 chunks (5,120 states, 51,200 deletions, 37,291 cache entries); chunk 040 is active. Remaining cache replay: 56 chunks, followed by aggregate all-import and global axiom audit.

**Queue progress:** chunk 040 passed (179.7 s). Coverage: 41/96 chunks, 5,248 source classes, 52,480 deletions, and 38,224 cache entries. Chunk 041 is active; 55 chunks remain.

**Queue checkpoint:** chunk 042 passed in 196.1 seconds. Coverage is 43/96 chunks (5,504 classes, 55,040 deletions, 40,405 cache entries); chunk 043 is active, with 53 chunks remaining. The corresponding 24 theorems in each completed chunk are checked axiom-free by the resumable builder.

**Queue update:** chunk 044 passed (202.1 s); 45/96 chunks now cover 5,760 source states, 57,600 deletions, and 42,467 cache entries. Chunk 045 is active; 51 chunks remain.

**Queue progress:** chunk 046 passed in 208.9 seconds. Coverage is 47/96 chunks (6,016 states, 60,160 deletion witnesses, 44,591 cache entries); chunk 047 is active. 49 chunks remain.

**Halfway checkpoint:** chunk 048 passed (224.8 s). Exactly 49/96 chunks have passed, covering 6,272 source states, 62,720 deletion witnesses, and 46,730 cache entries. Chunk 049 is active; 47 chunks remain before the full cache replay and aggregate axiom audit.

**Queue update:** chunk 050 passed (221.2 s). Coverage is 51/96 chunks: 6,528 sources, 65,280 deletions, 48,919 cache entries. Chunk 051 is active; 45 chunks remain before full cache-certificate replay.

Chunk 051 passed in 222.9 seconds (52/96 complete; 6,656 source classes and 66,560 deletions). Chunk 052 is active; 44 certificate chunks remain.

Chunk 052 passed in 236.7 seconds. Current coverage is 53/96 (6,912 source classes, 69,120 deletions, 52,252 cache entries); chunk 053 is active, with 43 chunks remaining.

Chunk 053 passed in 230.9 seconds. Coverage is 54/96 chunks, 6,912 source classes? [corrected cumulative index: 6,912 was through chunk 052; after chunk 053: 7,040 source classes and 70,400 deletions]. The cache-entry count for the first 7,040 columns is being recomputed from the certificate; chunk 054 is active and 42 chunks remain.

**Count correction:** each chunk contains 128 source columns. Therefore after `chunk 052` passes (indices 000--052), the correct coverage is 53/96 = 6,784 states and 51,150 cache entries. After `chunk 053` passes (indices 000--053), it is 54/96 = 6,912 states and 52,252 cache entries. The preceding progress line that assigned 6,912 states to completion through chunk 052 was off by one chunk; the later 6,912/52,252 figure is the verified current value. The current run is chunk 054.

**Queue update:** chunk 054 passed (250.2 s). Correct coverage is 55/96 chunks = 7,040 source states, 70,400 deletions, and 53,414 cache entries; chunk 055 is active. 41 chunks remain.

**Queue update:** chunk 055 passed in 250.4 seconds. Coverage is 56/96 chunks = 7,168 sources, 71,680 deletions, and 54,440 cache entries. Chunk 056 is active; 40 remain.

Chunk 056 passed (237.3 s); coverage is now 57/96 chunks = 7,296 source states, 72,960 deletions, and 55,396 cache entries. Chunk 057 is active; 39 chunks remain.

Chunk 057 passed (227.6 s). Coverage is now 58/96 chunks: 7,424 source states, 74,240 deletions, and 56,354 cache entries. Chunk 058 is active; 38 chunks remain.

Chunk 058 passed (233.4 s). Coverage is now 59/96 chunks = 7,552 source states, 75,520 deletion witnesses, and 57,416 cache entries. Chunk 059 is active; 37 chunks remain.

Chunk 059 passed (236.5 s). Coverage is exactly 60/96 chunks = 7,680 source states, 76,800 deletions, and 58,539 cache entries. Chunk 060 is active; 36 remain.

Chunk 060 passed (262.2 s). Coverage is 61/96 chunks = 7,808 source states, 78,080 deletion witnesses, and 59,718 cache entries. Chunk 061 is active; 35 chunks remain.

Chunk 061 passed in 238.6 seconds. Coverage is 62/96 chunks = 7,936 source states, 79,360 deletions, 60,797 cache entries. Chunk 062 is active; 34 remain.

Chunk 062 passed in 242 seconds. Coverage: 63/96 chunks = 8,064 sources, 80,640 deletions, and 61,841 cache entries. Chunk 063 is active; 33 remain.

Chunk 063 passed (252.1 s). Coverage is 64/96 chunks = 8,192 sources, 81,920 deletions, and 62,923 cache entries. Chunk 064 is active; 32 remain.

Chunk 064 passed in 262.9 seconds. Coverage is 65/96 chunks = 8,320 sources, 83,200 deletions, and 64,038 cache entries. Chunk 065 is active; 31 remain.

Chunk 065 passed in 242.5 seconds. Coverage is 66/96 chunks = 8,448 source states, 84,480 deletions, and 65,201 cache entries. Chunk 066 is active; 30 remain.

Chunk 066 passed (246.5 s). Coverage is 67/96 chunks = 8,576 source states, 85,760 deletions, 66,414 cache entries. Chunk 067 is active; 29 remain.

Chunk 067 passed (255.9 s). Coverage is 68/96 chunks = 8,704 source states, 87,040 deletion witnesses, and 67,458 cache entries. Chunk 068 is active; 28 remain.

Chunk 068 passed (259.7 s). Coverage is 69/96 chunks = 8,832 source states, 88,320 deletion witnesses, 68,516 cache entries. Chunk 069 is active; 27 remain.

Chunk 069 passed (285.3 s). Coverage: 70/96 chunks = 8,960 sources, 89,600 deletion witnesses, 69,588 cache entries. Chunk 070 is active; 26 remain.

Chunk 070 passed (292.4 s). Coverage is 71/96 chunks = 9,088 sources, 90,880 deletions, and 70,639 cache entries. Chunk 071 is active; 25 remain.

Chunk 071 passed in 269.5 seconds. Coverage is 72/96 chunks = 9,216 sources, 92,160 deletions, and 71,694 cache entries. Chunk 072 is active; 24 remain.

Chunk 072 passed in 288.4 seconds. Coverage is 73/96 chunks = 9,344 source states, 93,440 deletions, and 72,639 cache entries. Chunk 073 is active; 23 remain.

Chunk 073 passed (260.5 s). Coverage is 74/96 chunks = 9,472 sources, 94,720 deletions, 73,439 cache entries. Chunk 074 is active; 22 remain.

Chunk 074 passed in 269.3 seconds. Coverage is 75/96 chunks = 9,600 sources, 96,000 deletions, and 74,413 cache entries. Chunk 075 is active; 21 remain.

Chunk 075 passed (321.4 s). Coverage is 76/96 chunks = 9,728 sources, 97,280 deletions, and 75,476 cache entries. Chunk 076 is active; 20 remain.

Chunk 076 passed (287.7 s). Coverage is 77/96 chunks = 9,856 sources, 98,560 deletions, and 76,532 cache entries. Chunk 077 is active; 19 remain.

Chunk 077 passed in 288 seconds. Coverage: 78/96 chunks = 9,984 sources, 99,840 deletions, 77,477 cache entries. Chunk 078 is active; 18 remain.

Chunk 078 passed in 306.3 seconds. Coverage is 79/96 chunks = 10,112 sources, 101,120 deletions, 78,515 cache entries. Chunk 079 is active; 17 remain.

Chunk 079 passed (346 s). Coverage is 80/96 chunks = 10,240 source states, 102,400 deletions, and 79,529 cache entries. Chunk 080 is active; 16 remain.

Chunk 080 passed in 299.3 seconds (the build phase itself reported 285 s). Coverage: 81/96 chunks = 10,368 sources, 103,680 deletions, 80,651 cache entries. Chunk 081 is active; 15 remain.

Chunk 081 passed in 305.4 seconds. Coverage is 82/96 chunks = 10,496 sources, 104,960 deletions, and 81,709 cache entries. Chunk 082 is active; 14 remain.

Chunk 082 passed (304.6 s). Coverage: 83/96 chunks = 10,624 source states, 106,240 deletions, and 82,614 cache entries. Chunk 083 is active; 13 remain.

Chunk 083 passed (309.2 s). Coverage is 84/96 chunks = 10,752 sources, 107,520 deletions, and 83,588 cache entries. Chunk 084 is active; 12 remain.

Chunk 084 passed (324.9 s). Coverage is 85/96 chunks = 10,880 source states, 108,800 deletions, and 84,322 cache entries. Chunk 085 is active; 11 remain.

Chunk 085 passed in 266.8 seconds. Coverage is 86/96 chunks = 11,008 source states, 110,080 deletions, 85,257 cache entries. Chunk 086 is active; 10 remain.

Chunk 086 passed in 286.4 seconds. Coverage: 87/96 chunks = 11,136 sources, 111,360 deletions, 86,376 cache entries. Chunk 087 is active; 9 remain.

Chunk 087 passed (300.9 s). Coverage is 88/96 chunks = 11,264 sources, 112,640 deletions, and 87,473 cache entries. Chunk 088 is active; 8 remain.

Chunk 088 passed (297.7 s). Coverage is 89/96 chunks = 11,392 sources, 113,920 deletions, and 88,596 cache entries. Chunk 089 is active; 7 remain.

Chunk 089 passed (312.3 s). Coverage is 90/96 chunks = 11,520 sources, 115,200 deletions, and 89,659 cache entries. Chunk 090 is active; 6 remain.

Chunk 090 passed in 314.4 seconds. Coverage: 91/96 chunks = 11,648 source states, 116,480 deletions, 90,614 cache entries. Chunk 091 is active; 5 remain.

Chunk 091 passed (313.5 s). Coverage is 92/96 chunks = 11,776 sources, 117,760 deletions, and 91,680 cache entries. Chunk 092 is active; 4 remain.

Chunk 093 of the Lean replay passed: 93/96 chunks, 11,904 source states, 119,040 deletion witnesses, and 92,647 exact cache entries are covered; its 24 theorems are axiom-free under the recorded `#print axioms` check. The independent portable Python checker was rerun successfully against the certificate (SHA-256 `8641c2738e406e18d82094d8cf1a0bf70435240effa6654165e687a28951b891`): it checked 12,172 states, 121,720 deletion isomorphisms, 94,703 cache entries, and all column sums. These checks validate finite lift-cache semantics and do not establish the universal LP-Q bound or Erdős #23. Chunk 094 is active.

Chunk 094 passed: 94/96 chunks, 12,032 source states, 120,320 deletion witnesses, and 93,670 cache entries; all 24 replay theorems in this block are axiom-free. Chunk 095 is the final block and is now building. The independent Python certificate checker has also passed for all 12,172 states and all 121,720 deletion isomorphisms.


Lift-cache certificate replay completed on 2026-12-14. The first attempt on final chunk 095 failed because the generator asserted 128 source rows although the certificate contains only 12 rows in that final chunk. This was a replay-boundary bug, not a counterexample: the source array length is 12, and the remaining 116 positions were out of range. The generator now reads the actual certificate state count and emits a 12-row final block; all three final-block checks then passed. Finalizer verified chunks 000-009 against the 240-line saved axiom audit and chunks 010-095 against the per-block build log: 96 chunks, 12,172 actual order-ten states, 2,283 axiom-free Lean theorems, 121,720 deletion witnesses, and 94,703 exact cache entries. The independent JSON checker also passed all deletion isomorphisms and column sums. This closes only the finite lift-cache replay task; it does not verify the optimizer, density-band exclusions, graphon passage, or the universal conjecture.

Whole-project Lean audit rerun (2026-12-14): `lake build Erdos23` completed successfully (3,466 jobs). The root file contains 350 `#print axioms` checks; the captured run produced 350 records, with 343 declarations depending only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and seven reporting no axioms. A source scan found no `sorry`, `admit`, custom `axiom`, or custom `opaque` declarations in `Erdos23/*.lean`. This establishes build/kernel-check status for the imported Lean library, not that its conditional hypotheses follow from the recovered floating-point package. The unresolved bridge remains the absent exact optimizer certificate and missing all-order/graphon reduction.

The Lean data transport layer was checked separately by `workspace/erdos23_run/audit/verify_lift_lean_data_export.py`. It parses every generated Lean literal and compares it element-by-element with the hashed JSON source: 1,897 order-nine rows, 12,172 order-ten rows, all 121,720 packed deletion witnesses, and all 94,703 packed cache entries match exactly across 96 chunks. It also checks the three embedded hashes and confirms the final chunk has 12 states. This closes the JSON-to-Lean literal transcription check with an independent script; it does not prove the Python parser/checker itself inside Lean, nor the absent optimization claims.

`loc6` empty-four-root matrix coverage update (2026-12-14): `Erdos23.Loc6FourEmptyRootGraph7` now proves the full 16×16 stored matrix for root ID 7 by kernel reduction of the exact permutation sum; `lake build Erdos23.Loc6FourEmptyRootGraph7` passed (77 s). The root project now imports and audits this theorem. Together with the existing exact roots 0–6 and the zero matrices for IDs 23–37, 23/38 matrices in this block are now fully verified entrywise; IDs 8–22 (15 matrices) remain. The full `lake build Erdos23` then passed (3,468 jobs), and the refreshed 351-entry axiom audit reports only standard Lean axioms, with zero custom dependencies.

Completed the empty-four-root `loc6` table audit (2026-12-14). Direct Lean replays now prove the complete 16×16 matrix for root IDs 8–22; each of the 15 modules passed its kernel build and per-theorem `#print axioms` check. With the previously verified IDs 0–7 and the no-independent-four proof for IDs 23–37, all 38 root-indexed matrices in `Loc6FourEmptyRootCountTable` are now kernel-verified. The mapping to serialized block-0 row order remains checked by the exact Python replayer, not Lean. The root project imports all 15 new modules and audits their theorems. Final `lake build Erdos23` passed (3,498 jobs); 366 root axiom records were checked, all dependencies are among `propext`, `Classical.choice`, and `Quot.sound`, and there are no `sorry`, `admit`, or custom axiom/opaque declarations. The remaining localization-data work concerns the other nine `loc6` blocks, all `loc8` block semantics inside Lean, continuous graphon interpretation, and the absent data-specific PSD/SDP certificates.


The serialized block-0 row-order certificate is now checked inside Lean. `verify_loc6_block_semantics.py` emits the ten exact total-mass signatures for each of 38 graph roots, the corresponding 38 serialized-row signatures, and the graph-to-row map. `Loc6StoredRowAlignment.lean` proves the dimensions, map bijection, signature alignment, and uniqueness of both signature lists by kernel reduction. `verify_loc6_row_signature_lean_export.py` confirms the Lean literals exactly match the successful report JSON, which records hashes for `k6mats.pkl` and all seven `loc6` files. The matrix data extraction and float-to-integer rounding still rely on the independent Python checker; the new Lean result formalizes the row-map certificate, not every stored matrix entry. After adding this module, `lake build Erdos23` passed (3,500 jobs); the refreshed root audit has 372 records, with only standard Lean axiom dependencies and no custom dependencies. The six new declarations are audited.


Block-7 count semantics update (2026-12-14): all 38 root-indexed 15×15
matrices are now checked by Lean against the exact permutation-count
definition. The generator partitions each matrix proof by row to keep peak
memory bounded. The independent export verifier matched all 8,550 integer
entries, denominator 180, and reconstruction JSON. `lake env lean Erdos23.lean`
passed with all 38 block-7 modules imported. The refreshed root audit matched
all 676 `#print axioms` commands: 664 depend only on standard Lean axioms, 12
have no axiom dependencies, and zero custom dependencies were found. Original
binary64 extraction remains covered by the exact Python dyadic replay. This
At that checkpoint, block 8, the continuous
graphon identification, data-specific PSD/SDP certificates, and the universal
LP-Q/conjecture bridge remain open.

Block-8 count semantics update (2026-12-14): all 38 root-indexed 10×10
matrices are now checked by Lean against the exact permutation-count
semantics. The independent export verifier matched all 3,800 integer entries,
denominator 180, and reconstruction JSON. All 38 module `.olean` files are
fresh relative to their generated Lean sources, and all 38 imports and
`#print axioms` declarations are registered in `Erdos23.lean`. The combined
root audit passed with 714 records: 702 use only standard Lean axioms, 12
have no axiom dependencies, and zero have custom dependencies. Together with
block 7, this completes Lean entrywise count semantics for every `loc6` block
0–9. It does not formalize original pickle float decoding, the full graphon
interpretation, package-specific PSD/SDP certificates, or the universal
LP-Q/conjecture implication.

## LP-Q sparse certificate formalization update (2026-12-14)

The 104 generated wide-block Lean modules compiled successfully. The aggregate audit compiled 9,888 theorems (4,944 exact certificate checks plus 4,944 real-primal bound theorems); the audit found only the standard dependencies `propext`, `Classical.choice`, and `Quot.sound`, with zero custom axioms. The independent exact Python verifiers passed for 72 Graph Atlas graphs, 182 order-eight bipartite supports, 730 order-nine supports, and 4,032 order-ten supports. These establish finite exact dual-certificate validity for the exported instances.

Scope limit: the Lean bounds apply to each supplied finite LP instance. The mapping from the graph data to complete demand lists, and reconstruction of the claimed same-side shortest-path distances, still rely on external checkers. Neither the universal LP-Q statement nor the universal Γ bound has been proved, so the Erdős #23 conjecture remains open in this formalization.

Route review: LP-Q is a stronger proposed statement used as one attempted route; the reverse implication is not established. Pause further expansion of finite LP-Q examples after this batch. The next mathematical target is the Γ bound under the actual maximum-cut extension constraints (triangle-free edge additions, maximum-cut optimality, and actual demand pairs), alongside a direct max-cut formulation as an independent route. The finite certificate batch took minutes to compile; no meaningful ETA can be assigned to the remaining universal proof from source line count or disk size.

## Full Lean kernel audit and route review (2026-12-14)

The initial default-facet `lake build Erdos23` failed under the broad parallel build, with transient missing `.olean`/`.olean.private` reads and `std::bad_alloc`/stack-overflow exits. These were not accepted as proof failures: each listed target was rebuilt separately. All 38 `Loc6Block7Root` and all 38 `Loc6Block8Root` modules now have fresh `.olean` files; the one Lake exit-1 on Block7 Root9 was independently rerun by `lake env lean` and exited 0. All eight other failed Atlas/sparse targets also passed separate Lake builds. The full OLean target `lake build +Erdos23:olean` then succeeded (4,374 jobs).

The root axiom log was regenerated from current `Erdos23.lean`; the prior 714-entry log was stale and omitted the 72 Atlas checks. The current audit passes all 786 source checks: 774 declarations depend only on `propext`, `Classical.choice`, and/or `Quot.sound`; 12 report no axiom dependencies; none use custom axioms. The sparse LP-Q audit independently passes all 9,888 certificate/check-bound theorems across 104 modules, with zero custom axioms. The four exact Python verifiers also pass for the finite Graph Atlas/order 8/order 9/order 10 data.

Scope remains limited: sparse-certificate Lean theorems prove exact dual arithmetic for the supplied finite instances, while graph-state completeness and same-side distance reconstruction still depend on external checkers. The package's universal LP-Q claim and the universal Γ bound remain unproved; therefore the original Erdős #23 theorem is not complete. Other unresolved package claims listed above (including the continuous graphon identification and data-specific optimization certificates) also remain outside this kernel audit.

Route correction: the max-cut-to-LPQ feasibility bridge is already formalized, but the universal LP-Q statement is only a stronger proposed route, with no established reverse implication. Do not measure progress by adding more finite LP-Q samples. The next proof target is the Γ bound for actual triangle-free maximum-cut extensions, keeping direct max-cut inequalities as an independent route.

## LP-Q graph-semantics formalization prototype (2026-12-14)

The sparse-certificate generator now reconstructs an exact bipartition and all-pairs BFS distance/parent tables for each exported graph. It refuses a source instance if the graph is not connected and bipartite, or if the supplied demand/weight lists disagree with those graph semantics. This generator cross-check passed for all 4,944 exported instances across K8 (182), K7/order 9 (730), and order 10 (4,032), with all three source SHA-256 values unchanged.

Lean now checks the graph encoding, bipartition, distance/parent conditions, and exact eligible-demand/weight lists; a generic theorem derives that every accepted distance is the true shortest-walk distance. The checker had to use an explicit computable adjacency relation and a `Decidable` instance; a first version using classical propositional decidability could not be reduced by `decide` and was rejected. Representative first blocks passed for K8, K7/order 9, and order 10 (48 instances each). A sequential replay of all 104 generated blocks is in progress; no full-batch claim yet.

This only certifies semantics of each encoded instance. The proof that the external enumerators cover every connected bipartite graph in their claimed orders remains outside Lean. Universal LP-Q, Γ, and Erdős #23 remain open.

Live replay checkpoint (2026-12-14 17:42 local): sequential build script `workspace/erdos23_run/audit/build_lpq_sparse_lean.ps1` is running as exec session 64866. The latest fresh block log is `K7Order9WideBlock006.log`; seven WideBlock modules have fresh logs from this run. The first block in each family has already been manually compiled successfully as a representative check. Resume by polling that same session, not by starting a duplicate replay. The full run has not passed yet.

Live replay checkpoint update (2026-12-14 17:54 local): 20 of 104 WideBlock modules have completed successfully (all 16 K7/order-9 and all 4 K8 modules). The sequential runner has created the log for `Order10WideBlock000`, which is the current active target; its empty log means no errors have been emitted so far, not yet a completed module. The same process is still exec session 64866. Resume by polling it and count only blocks for which a subsequent module log has been created or the script reports a PASS.

LP-Q semantic replay progress (2026-12-14): the sequential build script reported `PASS 24/104 Order10WideBlock003`. This means all 16 K7/order-9 blocks, all 4 K8 blocks, and order-10 blocks 000–003 have completed successfully. The remaining order-10 blocks are 004–083. The process is still active; continue polling session 64866.

LP-Q semantic replay checkpoint (2026-12-14 18:18 local): the runner has completed 39 modules with no reported failure: all 16 K7/order-9 blocks, all 4 K8 blocks, and order-10 blocks 000–018. `Order10WideBlock019.log` is the current active target. Continue polling exec session 64866; this is still a partial build, not the aggregate audit.

LP-Q semantic replay milestone (2026-12-14): the runner explicitly reported `PASS 48/104 Order10WideBlock027`. Thus 28 order-10 blocks (000–027) and every K7/order-9 and K8 block have passed the direct Lean replay. 56 modules remain. No module failure has been reported. Aggregate axiom-log verification is still pending until all modules finish.

LP-Q semantic replay continuation (2026-12-14 18:33 local): polling the same process showed forward progress after the 48/104 milestone. Fifty modules have completed with no reported failure: all 20 K7/order-9 and K8 modules plus order-10 blocks 000–029. `Order10WideBlock031.log` is the active target; block 030 completed between checkpoints. 54 modules remain, followed by the aggregate theorem-axiom audit.

LP-Q semantic replay checkpoint (2026-12-14 18:37 local): 55 modules have passed by sequential progression, with `Order10WideBlock035.log` newly created as the active target. Completed coverage is all K7/order-9 and K8 blocks plus order-10 blocks 000–034. No failures have been emitted; the aggregate `#print axioms` replay remains to be run after module 104.

LP-Q semantic replay checkpoint (2026-12-14 18:42 local): 59 modules have completed successfully; the runner is on `Order10WideBlock039`. This covers all K7/order-9 and K8 modules plus order-10 blocks 000–038. There are 45 blocks left before the batch can be called compiled; then the 19,776-entry axiom log and source/olean freshness checker must pass.

LP-Q semantic replay progress (2026-12-14 18:48 local): 64 modules completed successfully; `Order10WideBlock044` is the current active target. This is all K7/order-9 and K8 modules plus order-10 blocks 000–043. Forty modules remain before aggregate import and axiom verification.

LP-Q semantic replay milestone (2026-12-14): runner explicitly reports `PASS 72/104 Order10WideBlock051`. Thus 52 of the 84 order-ten blocks (000–051), all 16 K7/order-9 blocks, and all 4 K8 blocks have passed. Thirty-two modules remain. The 19,776-theorem aggregate axiom audit has not yet run.

LP-Q semantic replay checkpoint (2026-12-14 19:06 local): 80 modules have completed successfully; `Order10WideBlock060` is the active target. Completed coverage includes order-10 blocks 000–059 plus all K7/order-9 and K8 blocks. Twenty-four modules remain before the aggregate axiom audit.

LP-Q semantic replay milestone (2026-12-14): runner explicitly reports `PASS 96/104 Order10WideBlock075`. All K7/order-9 and K8 modules plus order-10 blocks 000–075 have passed; only the final eight order-10 blocks 076–083 remain before aggregate imports and the 19,776-entry axiom audit.

## Completed finite replay and independent five-cycle route (2026-12-15)

All 104 sparse blocks compiled. The aggregate audit passed 19,776 declarations for 4,944 instances, covering exact dual arithmetic, graph semantics, shortest distances and real-primal bounds. No custom axioms were found. The current root audit passed 808 declarations with no custom axioms. Logs and JSON results are in `../workspace/erdos23_run/audit/`.

`Erdos23/CutTransfer.lean` proves that any graph admitting a homomorphism to the five-cycle has a bipartizing deletion set of size at most `|V|²/25`. The proof chooses the cheapest adjacent pair of fibers and rotates the alternating cut around the cycle. This does not show that every triangle-free graph admits such a homomorphism. The unrestricted conjecture, universal LP-Q and universal Γ bound remain open in this project.

## Five-cycle route boundary (2026-12-15)

The current root audit passes 808 declarations with zero custom axioms.
`Erdos23/Myc5Obstruction.lean` proves that the 11-vertex Mycielski graph of the five-cycle
is triangle-free and has no proper 3-coloring. Since the five-cycle is
3-colorable, this graph has no homomorphism to the five-cycle. This is an
obstruction to extending the five-cycle argument by a universal homomorphism,
not a counterexample to the deletion bound. The new theorem and obstruction
were compiled individually and included in the root axiom audit.


## Weighted extension and independent obstruction (2026-12-15)

The root axiom audit now passes 817 declarations with zero custom dependencies.
`Erdos23/WeightedFiveCycle.lean` proves the five-cycle homomorphism bound for
nonnegative rational vertex weights, with directed cost at most twice the
squared total weight divided by 25. It also proves that every cut of the
unit five-cycle misses at least one edge. `Erdos23/CyclicMass.lean` proves
that some pair along any permutation has product at most the square of the
mean. These are partial results. The Mycielski example rules out a universal
five-cycle homomorphism reduction. Its explicit cut leaves four edges.

### External certificate replay (2026-12-15)

The three-colour certificate's Python checker reproduced its reported
negative maximum exactly. See
`../workspace/erdos23_run/audit/external_three_colours/AUDIT.md`.
This is independent execution of the supplied checker, not a Lean proof
of its analytic assumptions or completeness. The unrestricted conjecture
remains unproved in the project.

## Sparse case and random cuts (2026-12-15)

The root audit now passes 820 declarations with no custom axioms.
`Erdos23/WeightedHalfCut.lean` proves the random-cut bound for rational
product weights and derives the conjectured deletion bound when
`e(G) ≤ 2|V|²/25`. This sparse case does not require triangle-freeness.
The density range above that threshold remains outside this argument.

## Blow-up invariance, dense neighborhood cut, and cactus moment bridges (2026-12-16)

The root audit now passes 841 declarations (820 prior + 21 new) with only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms, and zero `sorry`/`admit`/custom axioms:

- `Erdos23/Blowup.lean`: defines the uniform independent blow-up `blowupGraph G T` on `V × T`, proves triangle-freeness preservation (`blowupGraph_triangleFree`), the exact pullback formula (`directedMonoMass_blowup_pullback`), the exact fiber-representative averaging identity (`sum_directedMonoMass_fiber_sample`), the domination of every blow-up cut by `|T|²` times a base cut (`exists_base_cut_le_blowup`, `exists_base_uncut_le_blowup`), and full equivalence of the Erdős #23 bipartization bound under nonempty uniform blow-ups (`blowup_bipartizing_deletion_iff`).
- `Erdos23/NeighborhoodCut.lean`: proves the exact triangle-free neighborhood-cut identity (`neighborCut_directedMonoMass_add`), an elementary rational Cauchy–Schwarz inequality (`sq_sum_le_card_mul_sum_sq_rat`), the Erdős–Faudree–Pach–Spencer averaged neighborhood-cut bound `|V|² · uncut ≤ |V|² · e(G) - 4 e(G)²` (`exists_neighborCut_uncut_bound`), Mantel's theorem `4 e(G) ≤ |V|²` (`mantel_edge_bound`), the dense-case Erdős #23 bound for `e(G) ≥ |V|²/5` (`exists_bipartizing_deletion_of_dense`), and the combined outer-density theorem `exists_bipartizing_deletion_outside_mid_density` closing both `e(G) ≤ 2|V|²/25` and `e(G) ≥ |V|²/5`.
- `Erdos23/CactusMomentBridge.lean`: formalizes the remaining prose-only unicyclic (`C4` with attached trees) and bipartite cactus LP-Q arithmetic bridges from `CUT_DOMINANCE_BRIDGE_NOTE_2026-12-12.md`: `concave_quadratic_nonneg_of_endpoints`, `unicyclic_c4_weighted_shifted_square_bound`, `cactus_weighted_shifted_square_bound_ge_three`, `cactus_weighted_shifted_square_bound_two_long`, and `cactus_weighted_shifted_square_bound_two_c4`.

Remaining open obligations: the mid-density band `2|V|²/25 < e(G) < |V|²/5`, the graph-theoretic decomposition of unicyclic/cactus distances into bridge and cycle cut families, the universal LP-Q / Γ bound, and the full unrestricted Erdős #23 conjecture.

## End-to-end forest Γ, even-cycle Γ, and connected-component reduction (2026-12-16)

The root axiom audit now passes **859 declarations** (841 prior + 18 new): 14 declarations report no axioms, 845 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/SimpleGraphCut.lean`: exposed `cutSubgraph`, `uncutSubgraph`, `cutBoundarySubgraph`, `pairSeparatedBy`, `graphWalkDistance`, and `cutSubgraphDistance` for downstream module proofs, and added `shortestWalkLength_le_length`.
- `Erdos23/ForestGamma.lean`: proves the end-to-end graph-theoretic forest Γ bound (`forest_max_cut_gamma_bound`) and direct Erdős #23 corollary (`exists_bipartizing_deletion_of_forest_max_cut`) for any triangle-free finite simple graph whose maximum-cut crossing subgraph is acyclic (connected or disconnected), including `forest_card_edgeFinset_le` and `forest_path_length_eq_graphWalkDistance`.
- `Erdos23/EvenCycleGamma.lean`: defines the even cycle `evenCycleGraph k hk` (`C_{2k}`, `k ≥ 2`) and its half-cycle interval cuts `halfCycleCut`, proves boundary capacity `≤ 2` (`halfCycleCut_boundary_card_le_two`), exact separation count `2 * cyclicDist` (`halfCycleCut_separation_count`), exact shortest-walk distance identity (`evenCycle_graphWalkDistance_eq_cyclicDist`), and the end-to-end all-cut LP-Q Γ bound `evenCycle_all_cut_lpq_gamma_bound`.
- `Erdos23/ComponentReduction.lean`: proves square subadditivity (`sum_sq_le_sq_sum_of_nonneg`), general zero-crossing partition reduction (`exists_bipartizing_deletion_of_partition`), and connected-component reduction (`exists_bipartizing_deletion_of_connected_components`) for Erdős #23.

Remaining open obligations: graph-theoretic cut-family decompositions for unicyclic graphs with attached trees and general bipartite cacti, the mid-density band `2|V|²/25 < e(G) < |V|²/5`, the universal LP-Q / Γ bound, and the full unrestricted Erdős #23 conjecture.

## Unequal blow-ups, C5 sharpness, end-to-end unicyclic Γ, and mid-density cuts (2026-12-16)

The root axiom audit now passes **882 declarations** (859 prior + 23 new): 15 declarations report no axioms, 867 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/GeneralBlowup.lean`: defines the general unequal-class independent blow-up `generalBlowupGraph G m` on `Σ v, Fin (m v)`, proves triangle-freeness preservation (`generalBlowupGraph_triangleFree`), exact pullback to class-size weighted `directedMonoMass` (`directedMonoMass_generalBlowup_pullback`), exact dependent-Pi fiber-representative averaging (`sum_directedMonoMass_generalBlowup_sample`), fiber-constant cut optimality (`exists_base_cut_le_generalBlowup`), Erdős #23 for arbitrary unequal blow-ups of `C_5`-homomorphic graphs (`exists_generalBlowup_fiveCycle_bipartizing_deletion`), and exact extremal sharpness of the `1/25` constant on the uniform `k`-fold blow-up of `C_5` for every `k ≥ 1` (`fiveCycle_uniform_blowup_sharp`).
- `Erdos23/UnicyclicGamma.lean`: defines the connected unicyclic bipartite graph `unicyclicGraph hk root T` (`C_{2k}` for any `k ≥ 2` with arbitrary attached finite trees `T i`), proves exact shortest-walk distance decomposition into bridge + cycle distances (`unicyclic_graphWalkDistance_eq`), bridge-cut capacity `≤ 1` (`unicyclicBridgeCut_boundary_le_one`), half-cycle cut capacity `≤ 2` (`unicyclicHalfCycleCut_boundary_le_two`), exact bridge-cut separation count (`unicyclicBridgeCut_separation_count`), and the end-to-end all-cut LP-Q Γ bound `unicyclic_all_cut_lpq_gamma_bound` covering all even cycle lengths `L = 2k ≥ 4` (unifying `C_4` via `CactusMomentBridge` and `L ≥ 6`).
- `Erdos23/MidDensityCuts.lean`: proves structural cut theorems pushing into the mid-density band `2|V|²/25 < e(G) < |V|²/5`: independent-set Mantel cut (`exists_indepSet_cut_mantel_bound`), large independent set `|I| ≥ 3|V|/5` (`exists_bipartizing_deletion_of_large_indep_set`), large maximum degree `Δ ≥ 3|V|/5` (`exists_bipartizing_deletion_of_large_degree`), minimum-degree × vertex-degree neighborhood cut (`exists_bipartizing_deletion_of_deg_product`), and the edge-neighborhood seeded randomized cut (`exists_seeded_disjoint_indep_cut`, `exists_bipartizing_deletion_of_edge_seeded_cut`) beating `e(G)/2` by half the cross-edge count `e(N(u), N(v))`.

Remaining open obligations: graph-theoretic cut-family decomposition for general multi-cycle bipartite cacti, the remaining mid-density band `2|V|²/25 < e(G) < |V|²/5` without large independent sets or high `C_4`/degree structure, the universal LP-Q / Γ bound, and the full unrestricted Erdős #23 conjecture.

## Maximal triangle-free reduction, Andrásfai–Erdős–Sós, and C4-to-β bridge (2026-12-16)

The root axiom audit now passes **897 declarations** (882 prior + 15 new): 16 declarations report no axioms, 881 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/MaximalTriangleFree.lean`: defines `IsMaximalTriangleFree`, proves every finite triangle-free graph extends to a maximal triangle-free supergraph (`exists_maximalTriangleFree_supergraph`), proves deletion inheritance (`bipartizing_deletion_of_supergraph`), reduces Erdős #23 to maximal triangle-free graphs (`exists_bipartizing_deletion_of_maximalTriangleFree`), and proves diameter `≤ 2` (`maximalTriangleFree_exists_walk_le_two`).
- `Erdos23/AndrasfaiErdosSos.lean`: proves the full Andrásfai–Erdős–Sós theorem (`andrasfai_erdos_sos_bipartite`): every triangle-free finite simple graph with minimum degree strictly greater than `2|V|/5` is bipartite (via minimum-length odd closed walk + no-three-neighbors lemma + 5-vertex double counting), yielding zero-deletion Erdős #23 (`exists_bipartizing_deletion_of_min_degree_gt_two_fifths`).
- `Erdos23/EdgeSeededAverage.lean`: proves `directedCrossCount_neighbors_eq_two_mul`, `sum_directedCrossCount_over_edges` (`∑_{(u,v)} directedCrossCount(N(u), N(v)) = 2 * homC4Count G`), the averaged edge-seeded cut bound `4 e(G) · uncut ≤ 2 e(G)² - homC4Count G` (`exists_cut_le_edge_sub_homC4`), and the direct `C_4`-to-Erdős #23 bridge (`exists_bipartizing_deletion_of_homC4_bound`).

Remaining open obligations: the remaining mid-density band `2|V|²/25 < e(G) < |V|²/5` for maximal triangle-free graphs with `δ ≤ 2|V|/5`, `α < 3|V|/5`, and low `homC4Count`; graph-theoretic cut-family decomposition for general multi-cycle bipartite cacti; the universal LP-Q / Γ bound; and the full unrestricted Erdős #23 conjecture.

## Master residual reduction, pseudoforest Γ, and rational LDL^T verifier (2026-12-16)

The root axiom audit now passes **905 declarations** (897 prior + 8 new): 16 declarations report no axioms, 889 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/ResidualReduction.lean`: packages all unconditional reductions (`MaximalTriangleFree`, `WeightedHalfCut`, `NeighborhoodCut`, `AndrasfaiErdosSos`, `MidDensityCuts`, `EdgeSeededAverage`) into the single master theorem `erdos23_of_residual_core`, proving that Erdős #23 for all finite triangle-free graphs follows from the residual core `IsResidualCore H` (connected, diameter `≤ 2`, maximal triangle-free, `2|V|²/25 < e(H) < |V|²/5`, `δ(H) ≤ 2|V|/5`, `α(H) < 3|V|/5`, and `4 e(H) |V|²/25 < 2 e(H)² - homC4Count H`).
- `Erdos23/PseudoforestGamma.lean`: proves real square subadditivity (`sum_sq_le_sq_sum_of_nonneg_real`), general component-wise Γ subadditivity (`gamma_bound_of_component_bounds`), and the end-to-end all-cut LP-Q Γ bound for arbitrary disjoint unions of unicyclic bipartite graphs (`pseudoforest_unicyclic_components_gamma_bound`).
- `Erdos23/RationalLDLT.lean`: formalizes both direct `LDL^T` PSD soundness (`ldlt_factorization_psd`) and the computable exact rational Schur-complement / `LDL^T` PSD checker (`rationalLDLTCheck`, `rationalLDLTCheck_sound`) over `ℝ`, matching the exact rational algorithm of `verify_order7_rational_certs.py`.

Remaining open obligations: closing `IsResidualCore H` (the open mathematical core of Erdős #23), graph-theoretic cut-family decomposition for general multi-cycle bipartite cacti, exporting concrete order-7 rational SOS matrices into `rationalLDLTCheck`, and the full unrestricted conjecture.

## Minimal-counterexample degree lower bound, unified cactus Γ, and order-7 LDL^T kernel replay (2026-12-16)

The root axiom audit now passes **916 declarations** (905 prior + 11 new): 18 declarations report no axioms, 898 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/ResidualStrengthening.lean`: proves the vertex-extension deletion bound `2 |S| ≤ 2 |S'| + deg(v)` (`exists_bipartizing_deletion_extend_vertex`), vertex-bijection transport (`bipartizing_deletion_of_equiv`), and the strong-induction minimal-counterexample reduction `erdos23_of_minimal_residual_core`, adding the strict positive minimum-degree lower bound `(4|V| - 2) / 25 < δ(H) ≤ 2|V| / 5` on top of `IsResidualCore H`.
- `Erdos23/CactusGamma.lean`: proves the unified bipartite cactus LP-Q Γ bound `bipartite_cactus_unified_gamma_bound` covering all cycle-block counts `q = 0, 1, 2, ≥ 3` and arbitrary even cycle lengths `2 k_j ≥ 4`.
- `Erdos23/RationalLDLT.lean` & `Erdos23/Order7RationalCertCheck.lean`: adds scaled-integer `LDL^T` PSD soundness (`int_ldlt_factorization_psd`) and kernel-verifies (`decide`, zero `native_decide`) the exact integer-scaled rational `LDL^T` factorizations and real PSDness of representative `11 × 11` SOS blocks `(5, 11)` (rank 11) and `(5, 13)` (rank 4) from `additional_source/erdos23-barriers-order9/certificates/cert_o7_global_10_219.json.gz` (`o7GlobalBlock5_11_psd`, `o7GlobalBlock5_13_psd`).

Remaining open obligations: closing the minimal residual core (`IsResidualCore H` with `4|V| - 2 < 25 * δ(H)`, the open mathematical core of Erdős #23), replaying the remaining larger order-7 SOS blocks / cut contractions inside Lean if desired, and the full unrestricted conjecture.

## Small-order base cases and additional order-7 LDL^T kernel replays (2026-12-16)

The root axiom audit now passes **928 declarations** (916 prior + 12 new): 20 declarations report no axioms, 908 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/SmallOrderBase.lean`: proves that every non-bipartite triangle-free finite simple graph has at least 5 vertices (`five_le_card_of_triangleFree_not_isBipartite`) and at least 5 edges (`five_le_edges_of_triangleFree_not_isBipartite`), yielding unconditional bipartiteness for `|V| ≤ 4` and `e(G) ≤ 4`, unconditional Erdős #23 for all `|V| ≤ 5` (`erdos23_of_card_le_five`), and the order lower bound `6 ≤ Fintype.card V` for every graph in `IsResidualCore H` (`residualCore_card_ge_six`).
- `Erdos23/Order7RationalCertCheck2.lean`: kernel-verifies (`decide`, zero `native_decide`) the exact integer-scaled rational `LDL^T` factorizations and real PSDness of the `14 × 14` SOS block `(5, 9)` and `12 × 12` SOS block `(5, 10)` from `additional_source/erdos23-barriers-order9/certificates/cert_o7_global_10_219.json.gz` (`o7GlobalBlock5_9_psd`, `o7GlobalBlock5_10_psd`), bringing kernel-verified order-7 global SOS blocks to 4/18.

Remaining open obligations: closing the minimal residual core (`IsResidualCore H` with `6 ≤ |V|` and `4|V| - 2 < 25 * δ(H)`, the open mathematical core of Erdős #23), replaying the remaining 14 larger order-7 SOS blocks / cut contractions inside Lean if desired, and the full unrestricted conjecture.

## Order-7 global certificate half-coverage (9/18 SOS blocks) and 107-graph LHS negativity (2026-12-16)

The root axiom audit now passes **948 declarations** (928 prior + 20 new): 28 declarations report no axioms, 920 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and zero use custom axioms or `sorry`/`admit`:

- `Erdos23/Order7RationalCertCheck3.lean`: kernel-verifies (`decide`, zero `native_decide`) exact integer-scaled rational `LDL^T` factorizations and real PSDness for SOS blocks `(1, 0)` (12×12), `(5, 8)` (14×14), and `(5, 12)` (13×13) of `cert_o7_global_10_219.json.gz`.
- `Erdos23/Order7RationalCertCheck4.lean`: kernel-verifies exact integer-scaled rational `LDL^T` factorizations and real PSDness for SOS blocks `(5, 3)` (18×18) and `(5, 4)` (17×17), bringing kernel-verified order-7 global SOS blocks to **9/18**.
- `Erdos23/Order7GlobalLHSCheck.lean`: kernel-verifies that all 107 order-7 graph representatives in `G_7` are simple, symmetric, loopless, and triangle-free (`o7Graphs_all_triangleFree`), that all dual cut weights are nonnegative with positive sum (`o7GlobalCutWeights_valid`), and that the exact rational global certificate LHS (`D_2 ≤ 10/219`) is strictly negative on every graph `g : Fin 107` (`o7GlobalLHS_all_neg_int`, `o7GlobalLHS_all_neg_rat`).

Remaining open obligations: the remaining 9 larger SOS blocks of `cert_o7_global_10_219.json.gz` (up to 50×50) and the two order-7 tail certificates, `loc8` block semantics inside Lean, the minimal residual core (`IsResidualCore H` with `6 ≤ |V|` and `4|V| - 2 < 25 * δ(H)`), and the full unrestricted Erdős #23 conjecture.


## Complete order-7 rational certificate verification (54/54 SOS blocks), Clebsch barrier, basis edge-sums, and `loc8` alignment (2026-12-16)

The root axiom audit now passes **998 declarations** (948 prior + 50 new; +178 total over the 820 baseline): 42 declarations report no axioms, 956 depend only on Lean's standard `propext`, `Classical.choice`, and/or `Quot.sound`, and a full-tree scan of `formalization/Erdos23/` confirms zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, or `native_decide`:

- **Complete order-7 global rational certificate (`cert_o7_global_10_219.json.gz`, 18/18 SOS blocks + 107-graph LHS)**:
  - `Erdos23/RationalLDLT.lean`: added upper-triangular scaled-integer `LDL^T` PSD soundness (`int_ldlt_factorization_psd_triu`).
  - `Erdos23/Order7RationalCertCheck5.lean`..`Order7RationalCertCheck10.lean`: kernel-verified exact integer-scaled rational `LDL^T` factorizations and real PSDness for the remaining 9 global SOS blocks: `(5,5)`, `(5,6)`, `(5,7)`, `(5,1)`, `(5,2)`, `(5,0)` (32×32), `(3,2)` (24×24), `(3,1)` (32×32), and `(3,0)` (50×50), completing **18/18** global SOS blocks.
- **Complete order-7 tail rational certificates (`cert_o7_lower_tail_1_25.json.gz` & `cert_o7_upper_tail_1_25.json.gz`, 36/36 SOS blocks + 107-graph LHS)**:
  - `Erdos23/Order7TailLHSCheck.lean`: kernel-verified nonnegative dual cut weights (positive sum), nonnegative band-lift multipliers, and strict negativity `LHS(g) < 0` on all 107 graphs `g : Fin 107` for both the lower-tail and upper-tail `D_2 ≤ 1/25` certificates.
  - `Erdos23/Order7LowerTailSOS1.lean`..`Order7LowerTailSOS6.lean`: kernel-verified exact integer-scaled `LDL^T` PSDness for all **18/18** SOS blocks of `cert_o7_lower_tail_1_25.json.gz` (including 32×32 `(3,1)` and 50×50 `(3,0)`).
  - `Erdos23/Order7UpperTailSOS1.lean`..`Order7UpperTailSOS5.lean`: kernel-verified exact integer-scaled `LDL^T` PSDness for all **18/18** SOS blocks of `cert_o7_upper_tail_1_25.json.gz` (including 32×32 `(3,1)` and 50×50 `(3,0)`).
- **Order-7 basis cut-tensor edge-sum checks (`o7_basis_and_tensors.json.gz`)**:
  - `Erdos23/Order7BasisCheck.lean`: kernel-verified the exact edge-sum identities across all 107 graphs in `G_7` for every cut-tensor order `k = 0..5` (`o7CutEdgeSumK0_exact`..`o7CutEdgeSumK5_exact`).
- **Clebsch barrier graph (`erdos23-barriers-order9`)**:
  - `Erdos23/ClebschGraph.lean`: defined the 16-vertex 5-regular triangle-free Clebsch graph on `Fin 16`, kernel-verified triangle-freeness (`clebschGraph_triangleFree`), 5-regularity (`clebschGraph_five_regular`), 40 edges (`clebschGraph_edge_card`), and the explicit parity cut leaving 8 edges (`clebschGraph_bipartizing_deletion_eight`, `8 / 16² = 1/32 < 1/25`).
- **`loc8` root-graph and coordinate-permutation alignment (`loc8_block_semantics_validation.json`)**:
  - `Erdos23/Loc8Alignment.lean`: kernel-verified all 48 `loc8` block root graphs `sigma` are simple and triangle-free (`loc8_all_sigmas_triangleFree`) and all 48 stored coordinate permutations are exact bijections (`loc8_all_perms_bijective`).

### Honest boundary of what cannot be formalized from the recovered workspace
1. **Unrestricted Erdős #23 conjecture / minimal residual core (`IsResidualCore H` with `|V| ≥ 6`, `(4|V|-2)/25 < δ(H) ≤ 2|V|/5`, `α(H) < 3|V|/5`, low `homC4Count`)**: open mathematical problem; formalized up to the exact minimal-counterexample reduction `erdos23_of_minimal_residual_core`.
2. **Original floating-point LP/SDP runs (`workspace/erdos23_run/fa10/lp13.py`, `fa/solve_fa.py`) and `mcdata`**: the recovered bundle does not include exact rational dual certificates for the original floating-point runs or the original generator/flag-index source for `mcdata` (and `MCCutValidity.lean` already records why statewise PSDness fails on stored binary floats).
3. **Full 40,207,880-entry binary64 `loc8` matrix replay & continuous graphon measure-theoretic limit**: `Loc8Alignment.lean` kernel-verifies all 48 root graphs and coordinate permutations, while the 40M binary64 entries remain checked by the independent exact-dyadic Python replayer (`verify_loc8_block_semantics.py`); continuous graphon limit semantics remain outside the finite rational formalization.


## Sampling bridge, consistency checks, minimal non-bipartite residual core, and repository packaging (`jsp-000058`, 2026-12-16)

The reproducible audit script `scripts/audit_axioms.ps1` now passes **1,009 declarations** (`EXIT=0 TOTAL=1009 NO_AXIOMS=43 BAD=0`; +189 over the 820 baseline) with **0** forbidden tokens (`sorry`, `admit`, `axiom`, `opaque`, `native_decide`):

- **Route A (`Erdos23/Order7SamplingBridge.lean`, `Erdos23/Order7Consistency.lean`)**:
  - `comap_embedding_triangleFree`, `embedding_fin7_card_pos`, `order7_sampling_average_neg`, `count_embeddings_fixing_pair`, `order7_expected_edge_density_eq` (exact finite-population 7-vertex embedding edge-density expectation identity), `bipartizing_deletion_of_directed_uncut_density_le` (direct `D_2 ≤ μ → |S| ≤ (μ / 2) |V|²` bridge).
  - `o7Graphs_edgeCount_matches_basis` (all 107 graph representatives match `o7BasisEdgeCounts`), `o7Graphs_pairwise_distinct` (all 107 representatives pairwise distinct), and `o7Global_bound_vs_target` (`10/219 - 1/25 = 31/5475`).
- **Route B (`Erdos23/ResidualCoreProperties.lean`)**:
  - `IsMinimalNonBipResidualCore`, `minimalNonBipResidualCore_connected`, `minimalNonBipResidualCore_degree_ge_two_of_card_ge_seven`, and the strengthened master reduction `erdos23_of_minimal_nonbip_residual_core`.
- **Route C (`README.md`, `scripts/audit_axioms.ps1`, `.gitignore`, Git repo)**:
  - Packaged standalone Lean 4.36 repository tagged **`jsp-000058`** with one-command reproducible audit script and clean Git history.
