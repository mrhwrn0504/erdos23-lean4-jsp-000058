# Maximum-cut cut dominance: forest and bridge consequences

Date: 2026-12-12

## Setup

Let `G` be triangle-free, choose a maximum cut, let `B` be its crossing-edge
subgraph, and let `M` be the uncut edges. For every vertex set `S`, flipping
the cut side on `S` gives

\[
|M\cap\delta_G(S)|\le |B\cap\delta_G(S)|. \tag{1}
\]

Every `uv` in `M` has its endpoints on the same side. Thus its finite distance
in `B` is even; distance 2 would form a triangle with `uv`, so it is at least
4. A maximum-cut component of `B` cannot have a `G`-edge to another component:
flipping that whole component would increase the cut. Hence every `M` edge has
both endpoints in one component of `B`.

## Exact forest case

If `B` is a forest on `N` vertices, remove each edge `e` and let `S_e` be one
of the resulting tree components. Then `|B∩δ(S_e)|=1`, so (1) gives
`|M∩δ(S_e)|≤1`. Summing over forest edges counts each `uv∈M` exactly
`d_B(u,v)` times:

\[
\sum_{uv\in M}d_B(u,v)\le |E(B)|\le N-1.
\]

For `1≤d≤N−1`, the function `(d+1)^2/d=d+2+1/d` is increasing, hence
`(d+1)^2≤N^2 d/(N−1)`. Therefore

\[
\Gamma=\sum_{uv\in M}(d_B(u,v)+1)^2\le N^2.
\]

Since each summand is at least 25, `|M|≤N^2/25`. This proves Erdős #23
whenever a maximum cut has a forest as its crossing-edge graph. The same edge
cut summation proves LP-Q for any forest `B`.

## Bridge consequence for arbitrary `B`

For any bridge `e` of `B`, its component cut has `|B∩δ(S_e)|=1`; (1) yields
`|M∩δ(S_e)|≤1`. Thus each bridge separates at most one uncut edge. If `T_B`
is the block-cut tree of `B`, each `uv∈M` whose endpoints lie in distinct
blocks contributes once for each bridge on their block-tree path, and

\[
\sum_{uv\in M} b(u,v)\le \#\{\text{bridges of }B\},
\]

where `b(u,v)` is the number of bridges separating its endpoints. In
particular, at most as many `M` edges cross between bridge blocks as `B` has
bridges.

This is only a sparsity statement about cross-block demands. It does not bound
their full `B`-distances or the contributions internal to cyclic blocks, so it
does not prove the conjecture for general `B`.

## Exact cycle case for LP-Q

Let `B=C_n` and let `x` be LP-Q feasible. For each of the `n` cyclic intervals
`I` of length `floor(n/2)`, the cut has capacity 2. For any pair at cyclic
distance `d≤floor(n/2)`, exactly `2d` of these intervals separate its
endpoints. Summing the cut constraints gives `sum_p d_p x_p≤n`. Eligible
same-side distances are even and at least 4. For such `d`,
`(d+1)^2/d=d+2+1/d≤n` (the small cycle cases have no eligible pairs).
Consequently `sum_p (d_p+1)^2 x_p≤n^2`. Thus LP-Q holds for a cycle, as well
as for a forest. This does not yet cover a cyclic block with attached trees
or a graph with several cyclic blocks.

## Unicyclic case: all even cycle lengths

Let `B` be connected and unicyclic, with even cycle length `L≥6`, and put
`b=N−L` for the number of bridge edges off the cycle. For an eligible pair
`p`, let `t_p` be the number of bridge edges on its shortest path and let
`r_p` be the shorter cycle distance between the two attachment vertices
(zero if they attach at the same cycle vertex). Then `d_p=t_p+r_p`.

Each bridge cut has capacity 1, so summing its LP-Q constraint over all
bridges gives `sum_p t_p x_p≤b`. For each of the `L` cyclic intervals of
length `L/2`, include with each cycle vertex all its attached trees. Each
resulting cut has capacity 2; a pair whose attachment vertices have cycle
distance `r_p` is separated by exactly `2r_p` of these cuts. Hence
`sum_p r_p x_p≤L`. Therefore `sum_p d_p x_p≤b+L=N`.

Also `d_p≤t_p+L/2≤D:=b+L/2`. Since `d↦(d+1)^2/d=d+2+1/d` is increasing,
\[
\frac{(d_p+1)^2}{d_p}\le D+2+1/D\le b+L=N,
\]
where the last inequality follows from `L/2−2≥1` and `1/D≤1`.
Consequently `sum_p(d_p+1)^2x_p≤N^2`. This proves LP-Q for cycle length at
least 6, including arbitrary attached trees.

### The 4-cycle with attached trees

Let `B` have cycle `C4` and any attached trees. Write `b=N−4` for its bridge
count. For a pair `p`, let `t_p` count bridge edges on its shortest path and
let `r_p∈{0,1,2}` be the distance between its cycle attachment vertices.
Then `d_p=t_p+r_p`. Summing bridge cuts and the four length-2 cycle-interval
cuts gives `sum_p t_p x_p≤b` and `sum_p r_p x_p≤4`.

If `b=0`, there are no eligible pairs. Otherwise put `λ=N+2/b` and
`μ=N−1/2`. We claim pointwise `(t+r+1)^2≤λt+μr` for every eligible pair.
Bipartite parity and `d≥4` restrict the cases to `r=0,t≥4`; `r=1,t≥3`;
or `r=2,t≥2`, with `t≤b` in all cases. For each fixed `r`, the difference
`λt+μr−(t+r+1)^2` is concave in `t`, so it suffices to check interval
endpoints. The endpoint values are:

* `r=0`: at `t=4`, `4b−9+8/b≥0` for `b≥4`; at `t=b`, `2b+1`.
* `r=1`: at `t=3`, `4b−19/2+6/b>0` for `b≥3`; at `t=b`, `b+3/2`.
* `r=2`: at `t=2`, `4b−10+4/b≥0` for `b≥2`; at `t=b`, `0`.

Therefore `sum_p(d_p+1)^2x_p≤λb+4μ=(N+2/b)b+4(N−1/2)=N²`.
Together with the longer-cycle argument, this proves LP-Q for every connected
unicyclic bipartite graph with arbitrary attached trees.

The arithmetic portion is now Lean-formalized in
`Erdos23/TwoCutMomentBridge.lean`. The generic theorem
`cut_finset_capacity_bounds_distance_moment` sums arbitrary cut capacities to
bound the moment of the number of separating cuts. The corollary
`weighted_shifted_square_bound_of_two_cut_families` combines two such families
and the distance range `1≤d≤b+k` to prove the square-weight objective bound.
The decomposition of actual unicyclic graph distances into bridge and cycle
contributions, and the proof that the corresponding cut families have the
stated capacities and cover every distance contribution, are still only
written here and remain formalization obligations.
By applying the component bounds separately and using `sum_i N_i^2≤N^2`,
LP-Q also holds for every bipartite pseudoforest (each component is a tree or
unicyclic).

## Caution for multi-cycle extensions

The cut inequalities are a multicommodity cut condition. They cannot in
general be replaced by an assertion that the demands admit a fractional
edge-capacity routing: for series-parallel supply graphs, odd-spindle minors
are exactly the obstruction to cut-sufficiency. See Chekuri, Shepherd and
Weibel, *When the Cut Condition is Enough* (arXiv:1203.4041), Theorem 1.1.
This does not refute LP-Q; it means a multi-cycle proof must use the weighted
cut LP directly or first show that its particular eligible-pair demand system
avoids the obstruction.

The eligible-pair restriction does not remove the routing obstruction. For
odd `p≥3`, subdivide every edge of `K_{2,p}` once; call the two original
degree-`p` vertices `a,b` and the other original vertices `c_1,…,c_p`. Put unit
demand on `ab` and on a cycle through `c_1,…,c_p`. The supply graph is
bipartite and series-parallel; all demand pairs lie on the same side and have
supply distance exactly 4. The unit spindle instance satisfies the cut
condition but has no fractional routing (Chekuri–Shepherd–Weibel, Theorem
1.1 and the odd-spindle obstruction); subdivision preserves both properties.
Thus its demand indicator is LP-Q feasible but is not routable. Its objective
is only `25(p+1)`, while `N=3p+2` and `25(p+1)<N^2`, so this is not an LP-Q
counterexample. It pinpoints why flow existence cannot be the missing step.

## Cactus bound from blockwise first moments

Let `B` be a connected bipartite cactus with `q` cycle blocks of lengths
`L_1,…,L_q` and `b` bridges. For each cycle block, take its `L_i` half-cycle
interval cuts, including with each cycle vertex every attached component
outside that block. Each has capacity 2; a pair whose block path traverses
that cycle with arc distance `r_i` is separated by exactly `2r_i` such cuts.
Bridge cuts contribute one unit per bridge on the pair path. Summing all these
constraints gives
\[
\sum_p d_p x_p\le b+\sum_i L_i=|E(B)|=N-1+q.
\]
The block tree also gives
\[
d_p\le b+\sum_i L_i/2=N-1-\sigma,
\qquad \sigma:=\sum_i(L_i/2-1)\ge q.
\]
Since `f(d)=(d+1)^2/d=d+2+1/d` increases, these imply
`sum_p(d_p+1)^2x_p≤f(D)(N−1+q)` for any upper bound `D` on the distances.

This closes the cactus cases except possibly exactly two 4-cycle blocks:

* `q=0`: the forest proof applies; `q=1`: the unicyclic proof above applies.
* `q≥3`: `N≥1+3q`, so take `D=N−1−q`. Then
  `f(D)(N−1+q)=N^2−(q−1)^2+(N−1+q)/(N−1−q)≤N^2`, since the last
  ratio is at most 2 and `(q−1)^2≥4`.
* `q=2` with some `L_i≥6`: then `D≤N−4`, `N≥9`, and
  `f(D)≤f(N−4)≤N−1`; hence the objective is at most
  `(N−1)(N+1)<N²`.
* `q=2`, `L_1=L_2=4`: if `b=0`, the two cycle blocks share one articulation;
  the only eligible pair is the pair of opposite non-articulation vertices,
  with distance 4, and its LP variable is at most 1. If `b≥1`, put
  `r=∑_i r_i∈{0,1,2,3,4}`, `N=b+7`, `λ=N−1+1/b`, and `μ=N−1`. The two
  cycle cut families and bridge cuts give `sum r x≤8` and `sum t x≤b`. For
  every eligible pair, `d=t+r` is even and at least 4, so the least possible
  `t` for `r=0,1,2,3,4` is respectively `4,3,2,1,0`. The concave function
  `q_r(t)=λt+μr−(t+r+1)^2` is nonnegative at these lower endpoints (values
  `4b−1+4/b`, `4b−1+3/b`, `4b−1+2/b`, `4b−1+1/b`, `4b−1`) and at `t=b`
  (value `(4−r)(b+r)`). Hence it is nonnegative throughout each feasible
  interval, and
  `sum (d+1)^2x≤λb+8μ=(b+7)^2=N²`.

Thus LP-Q holds for every bipartite cactus.

## The full `C5` blow-up equality family

One maximum-cut graph of a blow-up of `C5` with five nonempty independent
classes of sizes `n_0,…,n_4` is the complete-bipartite blow-up of the path
`P5` on those classes: retain the four consecutive links and leave the fifth
cycle link uncut. In this path blow-up, the only eligible same-side class pair
at distance at least 4 is `(0,4)`. For any feasible LP-Q vector, each of the
four prefix cuts separates every pair in `V_0×V_4` and has capacity
`n_i n_{i+1}`. Summing the endpoint caps `x_{uv}≤1` gives the fifth bound `n_4 n_0`. Put `n_5=n_0`. Hence
\[
\sum_{u\in V_0,v\in V_4}x_{uv}\le\min_{0\le i<5}n_i n_{i+1}.
\]
The geometric mean and AM–GM give
\[
\min_i n_i n_{i+1}
\le\Bigl(\prod_{i=0}^4 n_i\Bigr)^{2/5}
\le\Bigl(\frac{N}{5}\Bigr)^2,
\]
so the LP-Q objective is at most `25(N/5)^2=N²`. Equality holds when all
five class sizes are equal. Thus the exact extremal equality family is covered
even though its maximum-cut graph is not a cactus.

Justification of the maximum-cut choice: for fixed colors of all other
vertices, the contribution of a `C5` part to the cut is linear in the colors
of its clones, so an optimal cut can be chosen with each part monochromatic.
Among cuts of the resulting weighted `C5`, an optimum leaves one minimum
weight link `n_i n_{i+1}` uncut: any cut leaves at least one link uncut, and
there is a cut leaving exactly any prescribed link uncut. Relabel so this
minimum link is the closing link `(4,0)`.

The weighted radius-two argument also covers this case. The general LP-Q inequality remains open.

## Finite path-blow-up LP scan

The reproducible script `path_blowup_lp_scan.py` tested 34,320 positive
integer class-size vectors for `P_m` with `5≤m≤8` and total class size at
most 16. It aggregated demands by class pair, imposed only the `m−1`
prefix-cut constraints of capacities `n_i n_{i+1}`, plus the endpoint bounds
`X_ij≤n_i n_j`, and maximized the weighted objective. The largest observed
ratio was exactly 1; the first maximizing instance reported was the five
singleton classes of `P5`. No violation was found. The computation uses
floating-point HiGHS and is only a finite stress test of a relaxation, not an
exact certificate or proof for all tree blow-ups. Per-path-length maxima were
not recorded, so this run does not establish whether longer paths have slack.

## Uniform blow-up inheritance

If LP-Q holds for a finite bipartite base graph `B` on `m` vertices, it also
holds for its uniform `k`-fold independent blow-up. For a feasible vector on
the blow-up, aggregate variables over each pair of clone classes and divide
by `k²`. Every cut of base vertices lifts to a union-of-classes cut whose
capacity is exactly `k²` times the base cut capacity, so the normalized
aggregate is LP-Q feasible on `B`. Distances between distinct clone classes
are the base distances; distinct clones in one class have distance 2 whenever
the base vertex has a neighbor and hence are not eligible. The objective is
therefore the base objective multiplied by `k²`, while the vertex bound is
`(km)²=k²m²`. Isolated base vertices contribute no eligible pairs. This
proves the lifting claim.

In particular, the forest result implies LP-Q for every equal-class blow-up
of a tree. The cactus result likewise lifts to equal-class blow-ups of
bipartite cacti. Unequal class sizes on a general tree remain open; the
finite path scan above is evidence only.

## A weighted path-packing inequality for tree blow-ups

For a tree blow-up with class masses `n_v`, aggregate a feasible LP-Q vector
to `X_{uv}` for each eligible pair of base classes. Endpoint bounds give
`X_{uv}≤n_u n_v`; every tree edge `ab` on the base path also gives
`X_{uv}≤n_a n_b`. If the path is `v_0=u,…,v_d=v`, there are `d+1` such
bounds (the endpoint product and the `d` edge products). Their product is
`(∏_{i=0}^d n_{v_i})²`. Hence
\[
X_{uv}\le (\prod_{i=0}^d n_{v_i})^{2/(d+1)}
\le \left(\frac{\sum_{i=0}^d n_{v_i}}{d+1}\right)^2,
\]
and so `(d+1)^2 X_{uv}≤(∑_{v∈P(u,v)}n_v)^2`. Consequently the LP-Q objective
is at most `N²` whenever the support paths of the positive aggregated demands
are pairwise vertex-disjoint, by summing these path-mass squares.

This isolates the remaining unequal-tree issue as overlapping demand paths:
the individual path-mass bound is sharp enough, but the current argument
does not prevent several overlapping paths from charging the same vertex
mass repeatedly. The cut constraints must be used to share that budget.

Equivalently, a sufficient core lemma for unequal tree blow-ups is the
following weighted tree packing inequality. Given a tree `T`, positive vertex
masses `a_v`, and nonnegative demands `X_uv` only on same-side pairs with
`d_T(u,v)≥4`, assume
\[
X_{uv}\le a_u a_v,
\qquad
\sum_{uv:,e\in P_T(u,v)}X_{uv}\le a_xa_y
\quad\text{for each edge }e=xy.
\]
Then prove
\[
\sum_{uv}(d_T(u,v)+1)^2X_{uv}\le\left(\sum_v a_v\right)^2.
\]
For a complete bipartite blow-up of `T`, these are exactly the endpoint and
base-edge-cut constraints after aggregating each class pair; proving this
lemma would therefore settle that tree-blow-up subclass. The pointwise AM–GM estimate covers disjoint demand paths. The overlapping case for trees of radius at most two follows from `Erdos23/RadiusTwo.lean`. See [the proof and limits](MULTI_ANGLE_2026-12-12.md) for the two cuts per branch and the distinction between the weighted result and the unweighted height argument. The two-center load bound in `Erdos23/TwinCenters.lean` extends this to diameter five. `Erdos23/Radial.lean` handles demands crossing a common center with both endpoints at the same fixed depth, of arbitrary size. `Erdos23/ConsecutiveDepth.lean` permits simultaneous loads at two consecutive depths, with each individual pair still equidistant from the center. General overlapping paths remain unresolved.

## Randomized diagnostic of the weighted tree lemma

Two additional floating-point LP searches were run as diagnostics, not proofs.
On paths `P_m`, for every `5≤m≤30`, 300 independent positive integer mass
vectors with entries in `[1,30]` were sampled (7,800 instances total). The
largest objective ratio was `0.897697710718` at masses
`(8,24,21,23,23,16,9)` on `P7`; the nonzero demand amounts were 115 on `(0,4)`,
72 on `(0,6)`, 224 on `(1,5)`, and 72 on `(2,6)`. On 2,000 random labeled
trees with `5≤|V|≤12` and masses in `[1,20]`, the largest ratio was
`0.858477464967`, at the five-vertex tree with edges
`(0,1),(0,2),(2,3),(1,4)`, masses `(16,20,17,17,19)`, and its sole eligible
demand `(3,4)` of amount 272. Both searches imposed the edge-congestion and
endpoint-product constraints in the weighted tree lemma. Neither found a
violation. These random samples are finite floating-point evidence only; they
do not resolve the overlapping-path case or establish the lemma.

The path maximum is informative about a proof strategy: the LP optimum used
four overlapping demand intervals, yet stayed below the bound. Therefore the
disjoint-path charging argument is too weak, but overlap itself is not an
immediate obstruction. A useful next obligation is to derive a dual inequality
that couples adjacent interval loads instead of bounding each path separately.

For the path instance attaining the largest sampled ratio, the LP solver's
primal solution and dual prices admit a short exact certificate. The active
variables were `X_04=115`, `X_06=72`, `X_15=224`, `X_26=72` on masses
`(8,24,21,23,23,16,9)`. Assign dual price 25 to the central edge constraint
`e=(2,3)`, whose capacity is `21·23=483`, and price 24 to the endpoint bound
`X_06≤a_0a_6=72`. These prices cover the four objective coefficients exactly:
paths `(0,4),(1,5),(2,6)` each cost 25 and use the central edge; path `(0,6)` costs 49 and is covered by 25+24. Thus the LP value is at most
`25·483+24·72=13,803`, and the displayed primal solution attains it. This
certifies that particular LP optimum exactly, with ratio
`13,803/124² < 1`; it does not establish a uniform dual construction.
