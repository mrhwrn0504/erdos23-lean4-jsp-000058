module

public import Erdos23.EvenCycleGamma
public import Erdos23.ForestGamma
public import Erdos23.CactusMomentBridge
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

public section

namespace Erdos23

/-- Adjacency relation of a connected unicyclic bipartite graph consisting of
the even cycle `C_{2k}` (`k ≥ 2`) with an attached tree `T i` rooted at each
cycle vertex `i : Fin (2 * k)`. -/
@[expose] def unicyclicAdj {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) :
    (Σ i, V i) → (Σ i, V i) → Prop
  | ⟨i, u⟩, ⟨j, v⟩ =>
    if h : i = j then (T i).Adj u (h ▸ v)
    else u = root i ∧ v = root j ∧ (evenCycleGraph k hk).Adj i j

/-- Connected unicyclic bipartite graph with cycle `C_{2k}` and attached trees `T i`. -/
@[expose] def unicyclicGraph {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj := unicyclicAdj hk root T
  symm.symm p q h := by
    rcases p with ⟨i, u⟩
    rcases q with ⟨j, v⟩
    unfold unicyclicAdj at h ⊢
    by_cases hij : i = j
    · subst hij
      simpa using (T i).symm.symm _ _ (by simpa using h)
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, dite_false] at h ⊢
      exact ⟨h.2.1, h.1, (evenCycleGraph k hk).symm.symm _ _ h.2.2⟩
  loopless.irrefl p h := by
    rcases p with ⟨i, u⟩
    unfold unicyclicAdj at h
    simp at h

/-- Bridge-edge component of distance in `unicyclicGraph`. -/
@[expose] noncomputable def unicyclicBridgeDist {k : ℕ} {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) :
    (Σ i, V i) → (Σ i, V i) → ℕ
  | ⟨i, u⟩, ⟨j, v⟩ =>
    if h : i = j then (T i).dist u (h ▸ v)
    else (T i).dist u (root i) + (T j).dist v (root j)

/-- Cycle-arc component of distance in `unicyclicGraph`. -/
@[expose] def unicyclicCycleDist {k : ℕ} {V : Fin (2 * k) → Type*}
    (p q : Σ i : Fin (2 * k), V i) : ℕ :=
  cyclicDist k p.1 q.1

/-- Lifting a walk inside an attached tree `T i` to `unicyclicGraph`. -/
def liftTreeWalk {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) (i : Fin (2 * k))
    {u v : V i} (w : (T i).Walk u v) :
    (unicyclicGraph hk root T).Walk ⟨i, u⟩ ⟨i, v⟩ :=
  w.map
    ({ toFun := fun x => ⟨i, x⟩
       map_rel' := by
         intro a b hab
         change unicyclicAdj hk root T ⟨i, a⟩ ⟨i, b⟩
         simp [unicyclicAdj, hab] } : SimpleGraph.Hom (T i) (unicyclicGraph hk root T))

theorem liftTreeWalk_length {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) (i : Fin (2 * k))
    {u v : V i} (w : (T i).Walk u v) :
    (liftTreeWalk hk root T i w).length = w.length := by
  simp [liftTreeWalk]

/-- Lifting a walk along the cycle `C_{2k}` to the root vertices of `unicyclicGraph`. -/
def liftCycleWalk {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i))
    {i j : Fin (2 * k)} (w : (evenCycleGraph k hk).Walk i j) :
    (unicyclicGraph hk root T).Walk ⟨i, root i⟩ ⟨j, root j⟩ :=
  w.map
    ({ toFun := fun x => ⟨x, root x⟩
       map_rel' := by
         intro a b hab
         have hne : a ≠ b := (evenCycleGraph k hk).ne_of_adj hab
         change unicyclicAdj hk root T ⟨a, root a⟩ ⟨b, root b⟩
         simp [unicyclicAdj, hne, hab] } :
      SimpleGraph.Hom (evenCycleGraph k hk) (unicyclicGraph hk root T))

theorem liftCycleWalk_length {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i))
    {i j : Fin (2 * k)} (w : (evenCycleGraph k hk).Walk i j) :
    (liftCycleWalk hk root T w).length = w.length := by
  simp [liftCycleWalk]

/-- Every walk in `unicyclicGraph` has length at least `bridgeDist + cycleDist`. -/
theorem unicyclicDist_le_walk_length {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) (hT : ∀ i, (T i).IsTree)
    {p q : Σ i : Fin (2 * k), V i} (w : (unicyclicGraph hk root T).Walk p q) :
    unicyclicBridgeDist root T p q + unicyclicCycleDist p q ≤ w.length := by
  induction w with
  | nil =>
    rename_i x
    rcases x with ⟨i, u⟩
    simp [unicyclicBridgeDist, unicyclicCycleDist, cyclicDist, cyclicOffset]
  | @cons x y z hxy tail ih =>
    rcases x with ⟨ix, ux⟩
    rcases y with ⟨iy, uy⟩
    rcases z with ⟨iz, uz⟩
    have hstep :
        unicyclicBridgeDist root T ⟨ix, ux⟩ ⟨iz, uz⟩ + unicyclicCycleDist ⟨ix, ux⟩ ⟨iz, uz⟩ ≤
          unicyclicBridgeDist root T ⟨iy, uy⟩ ⟨iz, uz⟩ + unicyclicCycleDist ⟨iy, uy⟩ ⟨iz, uz⟩ + 1 := by
      change unicyclicAdj hk root T ⟨ix, ux⟩ ⟨iy, uy⟩ at hxy
      unfold unicyclicAdj at hxy
      by_cases hixy : ix = iy
      · subst hixy
        have hadj : (T ix).Adj ux uy := by simpa using hxy
        have hcyc : unicyclicCycleDist ⟨ix, ux⟩ ⟨iz, uz⟩ = unicyclicCycleDist ⟨ix, uy⟩ ⟨iz, uz⟩ := rfl
        rw [hcyc]
        have htri : ∀ w : V ix, (T ix).dist ux w ≤ (T ix).dist uy w + 1 := by
          intro w
          obtain ⟨p', _, hp'⟩ := (hT ix).connected.exists_path_of_dist uy w
          have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj p')
          simp only [SimpleGraph.Walk.length_cons] at hle
          omega
        by_cases hixz : ix = iz
        · subst hixz
          have h1 := htri uz
          simp only [unicyclicBridgeDist, dite_true]
          omega
        · have h1 := htri (root ix)
          simp only [unicyclicBridgeDist, hixz, dite_false]
          omega
      · simp only [hixy, dite_false] at hxy
        rcases hxy with ⟨rfl, rfl, hcycAdj⟩
        have hcycStep : cyclicDist k ix iz ≤ cyclicDist k iy iz + 1 := by
          have h1 := cyclicDist_le_walk_length k hk
            (SimpleGraph.Walk.cons hcycAdj SimpleGraph.Walk.nil)
          -- Use triangle inequality via 1-step walk + shortest walk from iy to iz
          have hwalk := evenCycle_graphWalkDistance_eq_cyclicDist k hk iy iz
          classical
          have hex : ∃ p : (evenCycleGraph k hk).Walk iy iz, p.length = cyclicDist k iy iz := by
            have hconn : Nonempty ((evenCycleGraph k hk).Walk iy iz) := by
              by_cases hle : cyclicOffset k iy iz ≤ k
              · obtain ⟨p, _⟩ := exists_walk_iter_step k hk iy (cyclicOffset k iy iz)
                have heq : (cyclicStep k)^[cyclicOffset k iy iz] iy = iz := by
                  ext
                  rw [cyclicStep_iterate_val k iy (cyclicOffset k iy iz) (by omega)]
                  unfold cyclicOffset; have h1' := iy.isLt; have h2' := iz.isLt; split_ifs <;> omega
                exact ⟨p.copy rfl heq⟩
              · have hle' : cyclicOffset k iz iy ≤ 2 * k := by
                  unfold cyclicOffset; have h1' := iy.isLt; have h2' := iz.isLt; split_ifs <;> omega
                obtain ⟨p, _⟩ := exists_walk_iter_step k hk iz (cyclicOffset k iz iy)
                have heq : (cyclicStep k)^[cyclicOffset k iz iy] iz = iy := by
                  ext
                  rw [cyclicStep_iterate_val k iz (cyclicOffset k iz iy) hle']
                  unfold cyclicOffset; have h1' := iy.isLt; have h2' := iz.isLt; split_ifs <;> omega
                exact ⟨(p.copy rfl heq).reverse⟩
            obtain ⟨q, hq⟩ := exists_walk_attaining_shortestWalkLength (evenCycleGraph k hk) iy iz hconn
            rw [graphWalkDistance, dite_eq_left hconn] at hwalk
            exact ⟨q, hq.trans hwalk⟩
          obtain ⟨q, hq⟩ := hex
          have hle := cyclicDist_le_walk_length k hk (SimpleGraph.Walk.cons hcycAdj q)
          simp only [SimpleGraph.Walk.length_cons] at hle
          omega
        have hbrEq : unicyclicBridgeDist root T ⟨ix, root ix⟩ ⟨iz, uz⟩ =
            unicyclicBridgeDist root T ⟨iy, root iy⟩ ⟨iz, uz⟩ := by
          by_cases hxz : ix = iz
          · subst hxz
            have hyz : iy ≠ ix := Ne.symm hixy
            simp [unicyclicBridgeDist, hyz, SimpleGraph.dist_comm]
          · by_cases hyz : iy = iz
            · subst hyz
              simp [unicyclicBridgeDist, hxz, SimpleGraph.dist_comm]
            · simp [unicyclicBridgeDist, hxz, hyz]
        change unicyclicBridgeDist root T ⟨ix, root ix⟩ ⟨iz, uz⟩ + cyclicDist k ix iz ≤
          unicyclicBridgeDist root T ⟨iy, root iy⟩ ⟨iz, uz⟩ + cyclicDist k iy iz + 1
        omega
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The true shortest-walk distance in `unicyclicGraph` decomposes exactly as
`unicyclicBridgeDist + unicyclicCycleDist`. -/
theorem unicyclic_graphWalkDistance_eq {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) (hT : ∀ i, (T i).IsTree)
    (p q : Σ i : Fin (2 * k), V i) :
    graphWalkDistance (unicyclicGraph hk root T) p q =
      unicyclicBridgeDist root T p q + unicyclicCycleDist p q := by
  classical
  have hex : ∃ w : (unicyclicGraph hk root T).Walk p q,
      w.length = unicyclicBridgeDist root T p q + unicyclicCycleDist p q := by
    rcases p with ⟨i, u⟩
    rcases q with ⟨j, v⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨wt, _, hwt⟩ := (hT i).connected.exists_path_of_dist u v
      refine ⟨liftTreeWalk hk root T i wt, ?_⟩
      rw [liftTreeWalk_length, hwt]
      simp [unicyclicBridgeDist, unicyclicCycleDist, cyclicDist, cyclicOffset]
    · obtain ⟨w1, _, hw1⟩ := (hT i).connected.exists_path_of_dist u (root i)
      obtain ⟨w2, _, hw2⟩ := (hT j).connected.exists_path_of_dist (root j) v
      -- Shortest walk on evenCycleGraph from i to j
      have hcyc : ∃ wc : (evenCycleGraph k hk).Walk i j, wc.length = cyclicDist k i j := by
        by_cases hle : cyclicOffset k i j ≤ k
        · have hd : cyclicDist k i j = cyclicOffset k i j := by
            unfold cyclicDist cyclicOffset at hle ⊢
            have h1 := i.isLt; have h2 := j.isLt; split_ifs at hle ⊢ <;> omega
          obtain ⟨wc, hwc⟩ := exists_walk_iter_step k hk i (cyclicOffset k i j)
          have heq : (cyclicStep k)^[cyclicOffset k i j] i = j := by
            ext
            rw [cyclicStep_iterate_val k i (cyclicOffset k i j) (by omega)]
            unfold cyclicOffset; have h1 := i.isLt; have h2 := j.isLt; split_ifs <;> omega
          exact ⟨wc.copy rfl heq, by simp [hwc, hd]⟩
        · have hd : cyclicDist k i j = cyclicOffset k j i := by
            unfold cyclicDist cyclicOffset at hle ⊢
            have h1 := i.isLt; have h2 := j.isLt; split_ifs at hle ⊢ <;> omega
          have hle' : cyclicOffset k j i ≤ 2 * k := by
            unfold cyclicOffset; have h1 := i.isLt; have h2 := j.isLt; split_ifs <;> omega
          obtain ⟨wc, hwc⟩ := exists_walk_iter_step k hk j (cyclicOffset k j i)
          have heq : (cyclicStep k)^[cyclicOffset k j i] j = i := by
            ext
            rw [cyclicStep_iterate_val k j (cyclicOffset k j i) hle']
            unfold cyclicOffset; have h1 := i.isLt; have h2 := j.isLt; split_ifs <;> omega
          exact ⟨(wc.copy rfl heq).reverse, by simp [hwc, hd]⟩
      obtain ⟨wc, hwc⟩ := hcyc
      let w := ((liftTreeWalk hk root T i w1).append (liftCycleWalk hk root T wc)).append
        (liftTreeWalk hk root T j w2)
      refine ⟨w, ?_⟩
      simp only [w, SimpleGraph.Walk.length_append, liftTreeWalk_length, liftCycleWalk_length,
        hw1, hwc, hw2, unicyclicBridgeDist, unicyclicCycleDist, hij, dite_false]
      rw [SimpleGraph.dist_comm (G := T j) (u := root j) (v := v)]
      omega
  obtain ⟨w, hw⟩ := hex
  have hconn : Nonempty ((unicyclicGraph hk root T).Walk p q) := ⟨w⟩
  rw [graphWalkDistance, dite_eq_left hconn]
  obtain ⟨q', hq'⟩ := exists_walk_attaining_shortestWalkLength (unicyclicGraph hk root T) p q hconn
  have hle1 : shortestWalkLength (unicyclicGraph hk root T) p q hconn ≤
      unicyclicBridgeDist root T p q + unicyclicCycleDist p q := by
    rw [← hw]
    exact shortestWalkLength_le_length (unicyclicGraph hk root T) w
  have hle2 : unicyclicBridgeDist root T p q + unicyclicCycleDist p q ≤
      shortestWalkLength (unicyclicGraph hk root T) p q hconn := by
    rw [← hq']
    exact unicyclicDist_le_walk_length hk root T hT q'
  exact le_antisymm hle1 hle2

/-- The side of `T i \ {e}` not containing `root i`, embedded in `Σ j, V j`. -/
noncomputable def unicyclicBridgeCut {k : ℕ} {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i))
    (i : Fin (2 * k)) (e : Sym2 (V i)) : Finset (Σ j, V j) := by
  classical
  exact Finset.univ.filter fun p =>
    ∃ h : p.1 = i, ¬ ((T i).deleteEdges {e}).Reachable (root i) (h ▸ p.2)

/-- Lifted half-cycle cut in `unicyclicGraph`: includes every attached tree
rooted at a vertex in `halfCycleCut k j`. -/
def unicyclicHalfCycleCut {k : ℕ} {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] (j : Fin (2 * k)) : Finset (Σ i, V i) :=
  Finset.univ.filter fun p => p.1 ∈ halfCycleCut k j

/-- Every bridge cut in `unicyclicGraph` has boundary cardinality at most 1. -/
theorem unicyclicBridgeCut_boundary_le_one {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (T i).Adj]
    (_hT : ∀ i, (T i).IsTree) (i : Fin (2 * k)) {e : Sym2 (V i)} (_he : e ∈ (T i).edgeFinset)
    [DecidableRel (unicyclicGraph hk root T).Adj] :
    (cutEdgeBoundaryFinset (unicyclicGraph hk root T) (unicyclicBridgeCut root T i e)).card ≤ 1 := by
  classical
  let eLift : Sym2 (Σ j, V j) := Sym2.map (fun x => (⟨i, x⟩ : Σ j, V j)) e
  have hsub : cutEdgeBoundaryFinset (unicyclicGraph hk root T) (unicyclicBridgeCut root T i e) ⊆
      {eLift} := by
    intro x hx
    obtain ⟨p, q⟩ := x
    unfold cutEdgeBoundaryFinset at hx
    obtain ⟨hAdj, hsep⟩ := Finset.mem_filter.mp hx
    have hpq : (unicyclicGraph hk root T).Adj p q := by
      simpa [SimpleGraph.mem_edgeFinset] using hAdj
    have hcross : (p ∈ unicyclicBridgeCut root T i e) ≠ (q ∈ unicyclicBridgeCut root T i e) := by
      simpa [pairSeparatedBy, Sym2.lift_mk] using hsep
    rcases p with ⟨ip, up⟩
    rcases q with ⟨iq, uq⟩
    change unicyclicAdj hk root T ⟨ip, up⟩ ⟨iq, uq⟩ at hpq
    unfold unicyclicAdj at hpq
    by_cases hpqEq : ip = iq
    · subst hpqEq
      have hTadj : (T ip).Adj up uq := by simpa using hpq
      by_cases hip : ip = i
      · subst hip
        have hcrossT :
            (¬ ((T ip).deleteEdges {e}).Reachable (root ip) up) ≠
              (¬ ((T ip).deleteEdges {e}).Reachable (root ip) uq) := by
          simpa [unicyclicBridgeCut] using hcross
        have hnotReach : ¬ ((T ip).deleteEdges {e}).Reachable up uq := by
          intro hr
          apply hcrossT
          apply propext
          constructor <;> intro hn h'
          · exact hn (h'.trans hr.symm)
          · exact hn (h'.trans hr)
        have heq : s(up, uq) = e := by
          by_contra hne
          have hdel : ((T ip).deleteEdges {e}).Adj up uq := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hTadj, by simpa using hne⟩
          exact hnotReach hdel.reachable
        simp only [Finset.mem_singleton, eLift]
        rw [← heq, Sym2.map_mk]
      · exfalso
        apply hcross
        simp [unicyclicBridgeCut, hip]
    · simp only [hpqEq, dite_false] at hpq
      rcases hpq with ⟨rfl, rfl, _⟩
      exfalso
      apply hcross
      have hroot : ∀ j : Fin (2 * k), (⟨j, root j⟩ : Σ m, V m) ∉ unicyclicBridgeCut root T i e := by
        intro j hmem
        simp only [unicyclicBridgeCut, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨rfl, hn⟩
        exact hn (SimpleGraph.Reachable.refl (root j))
      simp [hroot ip, hroot iq]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Every lifted half-cycle cut in `unicyclicGraph` has boundary cardinality at most 2. -/
theorem unicyclicHalfCycleCut_boundary_le_two {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (T i).Adj]
    (j : Fin (2 * k)) [DecidableRel (unicyclicGraph hk root T).Adj] :
    (cutEdgeBoundaryFinset (unicyclicGraph hk root T) (unicyclicHalfCycleCut (V := V) j)).card ≤ 2 := by
  classical
  have hle :
      (cutEdgeBoundaryFinset (unicyclicGraph hk root T) (unicyclicHalfCycleCut (V := V) j)).card ≤
        (cutEdgeBoundaryFinset (evenCycleGraph k hk) (halfCycleCut k j)).card := by
    refine Finset.card_le_card_of_injOn
      (fun x => Sym2.map Sigma.fst x) ?_ ?_
    · intro x hx
      obtain ⟨p, q⟩ := x
      obtain ⟨hAdj, hsep⟩ := Finset.mem_filter.mp hx
      have hpq : (unicyclicGraph hk root T).Adj p q := by
        simpa [SimpleGraph.mem_edgeFinset] using hAdj
      have hcross : (p.1 ∈ halfCycleCut k j) ≠ (q.1 ∈ halfCycleCut k j) := by
        simpa [pairSeparatedBy, Sym2.lift_mk, unicyclicHalfCycleCut] using hsep
      have hne : p.1 ≠ q.1 := by
        intro heq; rw [heq] at hcross; exact hcross rfl
      rcases p with ⟨ip, up⟩
      rcases q with ⟨iq, uq⟩
      change unicyclicAdj hk root T ⟨ip, up⟩ ⟨iq, uq⟩ at hpq
      simp only [unicyclicAdj, hne, dite_false] at hpq
      dsimp only
      rw [Sym2.map_mk, Finset.mem_coe]
      unfold cutEdgeBoundaryFinset
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨hpq.2.2, by simpa [pairSeparatedBy, Sym2.lift_mk] using hcross⟩
    · intro x hx y hy hxy
      obtain ⟨p1, q1⟩ := x
      obtain ⟨p2, q2⟩ := y
      obtain ⟨hAdj1, hsep1⟩ := Finset.mem_filter.mp hx
      obtain ⟨hAdj2, hsep2⟩ := Finset.mem_filter.mp hy
      have hpq1 : (unicyclicGraph hk root T).Adj p1 q1 := by
        simpa [SimpleGraph.mem_edgeFinset] using hAdj1
      have hpq2 : (unicyclicGraph hk root T).Adj p2 q2 := by
        simpa [SimpleGraph.mem_edgeFinset] using hAdj2
      have hne1 : p1.1 ≠ q1.1 := by
        intro heq
        have hcross : (p1.1 ∈ halfCycleCut k j) ≠ (q1.1 ∈ halfCycleCut k j) := by
          simpa [pairSeparatedBy, Sym2.lift_mk, unicyclicHalfCycleCut] using hsep1
        rw [heq] at hcross; exact hcross rfl
      have hne2 : p2.1 ≠ q2.1 := by
        intro heq
        have hcross : (p2.1 ∈ halfCycleCut k j) ≠ (q2.1 ∈ halfCycleCut k j) := by
          simpa [pairSeparatedBy, Sym2.lift_mk, unicyclicHalfCycleCut] using hsep2
        rw [heq] at hcross; exact hcross rfl
      rcases p1 with ⟨ip1, up1⟩; rcases q1 with ⟨iq1, uq1⟩
      rcases p2 with ⟨ip2, up2⟩; rcases q2 with ⟨iq2, uq2⟩
      change unicyclicAdj hk root T ⟨ip1, up1⟩ ⟨iq1, uq1⟩ at hpq1
      change unicyclicAdj hk root T ⟨ip2, up2⟩ ⟨iq2, uq2⟩ at hpq2
      simp only [unicyclicAdj, hne1, hne2, dite_false] at hpq1 hpq2
      rcases hpq1 with ⟨rfl, rfl, _⟩
      rcases hpq2 with ⟨rfl, rfl, _⟩
      simp only [Sym2.map_mk, Sym2.eq_iff] at hxy ⊢
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
  exact hle.trans (halfCycleCut_boundary_card_le_two k hk j)

/-- Exact count of bridge cuts separating `p` and `q` in `unicyclicGraph` equals
`unicyclicBridgeDist root T p q`. -/
theorem unicyclicBridgeCut_separation_count {k : ℕ} {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (T i).Adj]
    (hT : ∀ i, (T i).IsTree) (p q : Σ i : Fin (2 * k), V i) :
    (∑ i : Fin (2 * k),
      ((T i).edgeFinset.filter fun e =>
        decide ((p ∈ unicyclicBridgeCut root T i e) ≠ (q ∈ unicyclicBridgeCut root T i e))).card) =
      unicyclicBridgeDist root T p q := by
  classical
  have htree_count : ∀ (i : Fin (2 * k)) (u v : V i),
      ((T i).edgeFinset.filter fun e =>
        decide ((¬ ((T i).deleteEdges {e}).Reachable (root i) u) ≠
          (¬ ((T i).deleteEdges {e}).Reachable (root i) v))).card = (T i).dist u v := by
    intro i u v
    obtain ⟨path, hpath, hlen⟩ := (hT i).connected.exists_path_of_dist u v
    have hset :
        ((T i).edgeFinset.filter fun e =>
          decide ((¬ ((T i).deleteEdges {e}).Reachable (root i) u) ≠
            (¬ ((T i).deleteEdges {e}).Reachable (root i) v))) =
          path.edges.toFinset := by
      ext e
      simp only [Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq]
      constructor
      · rintro ⟨_, hsep⟩
        have hnotReach : ¬ ((T i).deleteEdges {e}).Reachable u v := by
          intro hr
          apply hsep
          apply propext
          constructor <;> intro hn h'
          · exact hn (h'.trans hr.symm)
          · exact hn (h'.trans hr)
        exact (forest_path_edge_cut_separates_iff (T i) (hT i).isAcyclic path hpath e).mp hnotReach
      · intro hePath
        have hnotReach : ¬ ((T i).deleteEdges {e}).Reachable u v :=
          (forest_path_edge_cut_separates_iff (T i) (hT i).isAcyclic path hpath e).mpr hePath
        have heFin : e ∈ (T i).edgeFinset := by
          simpa [SimpleGraph.mem_edgeFinset] using path.edges_subset_edgeSet hePath
        refine ⟨heFin, ?_⟩
        intro hsame
        -- In a tree, deleting e leaves two components; if u and v have the same reachability
        -- from root i, then they are in the same component of T i \ {e}, contradicting hnotReach
        have hsepOut :=
          (forest_edge_component_separates_iff_delete_unreachable
            (T i) (hT i).isAcyclic ((hT i).connected u v) (u := e.out.1) (v := e.out.2)).mpr
            (by simpa [e.out_eq] using hnotReach)
        -- Use forest_edge_component_separates_iff on root i vs u and root i vs v
        by_cases hru : ((T i).deleteEdges {e}).Reachable (root i) u
        · have hrv : ((T i).deleteEdges {e}).Reachable (root i) v := by
            by_contra hn
            exact (hsame.mpr hn) hru
          exact hnotReach (hru.symm.trans hrv)
        · have hrv : ¬ ((T i).deleteEdges {e}).Reachable (root i) v := hsame.mp hru
          have hsep1 :=
            (forest_edge_component_separates_iff_delete_unreachable
              (T i) (hT i).isAcyclic ((hT i).connected (root i) u) (u := e.out.1) (v := e.out.2)).mpr
              (by simpa [e.out_eq] using hru)
          have hsep2 :=
            (forest_edge_component_separates_iff_delete_unreachable
              (T i) (hT i).isAcyclic ((hT i).connected (root i) v) (u := e.out.1) (v := e.out.2)).mpr
              (by simpa [e.out_eq] using hrv)
          by_cases hrS : root i ∈ forestEdgeComponent (T i) e.out.1 e.out.2 <;>
          by_cases huS : u ∈ forestEdgeComponent (T i) e.out.1 e.out.2 <;>
          by_cases hvS : v ∈ forestEdgeComponent (T i) e.out.1 e.out.2 <;>
            simp_all
    rw [hset, List.toFinset_card_of_nodup hpath.edges_nodup]
    simpa using hlen
  rcases p with ⟨ip, up⟩
  rcases q with ⟨iq, uq⟩
  by_cases hij : ip = iq
  · subst hij
    rw [Finset.sum_eq_single ip]
    · simp only [unicyclicBridgeDist, dite_true]
      convert htree_count ip up uq using 2
      ext e
      simp [unicyclicBridgeCut]
    · intro j _ hjne
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      simp [unicyclicBridgeCut, Ne.symm hjne]
    · intro h; exact False.elim (h (Finset.mem_univ ip))
  · have hsplit :
        (∑ i : Fin (2 * k),
          ((T i).edgeFinset.filter fun e =>
            decide ((⟨ip, up⟩ ∈ unicyclicBridgeCut root T i e) ≠
              (⟨iq, uq⟩ ∈ unicyclicBridgeCut root T i e))).card) =
        ((T ip).edgeFinset.filter fun e =>
            decide ((⟨ip, up⟩ ∈ unicyclicBridgeCut root T ip e) ≠
              (⟨iq, uq⟩ ∈ unicyclicBridgeCut root T ip e))).card +
        ((T iq).edgeFinset.filter fun e =>
            decide ((⟨ip, up⟩ ∈ unicyclicBridgeCut root T iq e) ≠
              (⟨iq, uq⟩ ∈ unicyclicBridgeCut root T iq e))).card := by
      have hsub : ({ip, iq} : Finset (Fin (2 * k))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hij]
      · intro j _ hj
        have h1 : j ≠ ip := fun h => hj (by simp [h])
        have h2 : j ≠ iq := fun h => hj (by simp [h])
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _
        simp [unicyclicBridgeCut, Ne.symm h1, Ne.symm h2]
    rw [hsplit]
    have hp :
        ((T ip).edgeFinset.filter fun e =>
            decide ((⟨ip, up⟩ ∈ unicyclicBridgeCut root T ip e) ≠
              (⟨iq, uq⟩ ∈ unicyclicBridgeCut root T ip e))).card = (T ip).dist up (root ip) := by
      convert htree_count ip up (root ip) using 2
      ext e
      simp [unicyclicBridgeCut, Ne.symm hij, SimpleGraph.Reachable.refl]
    have hq :
        ((T iq).edgeFinset.filter fun e =>
            decide ((⟨ip, up⟩ ∈ unicyclicBridgeCut root T iq e) ≠
              (⟨iq, uq⟩ ∈ unicyclicBridgeCut root T iq e))).card = (T iq).dist uq (root iq) := by
      convert htree_count iq uq (root iq) using 2
      ext e
      simp [unicyclicBridgeCut, hij, SimpleGraph.Reachable.refl, ne_comm]
    rw [hp, hq]
    simp [unicyclicBridgeDist, hij]

/-- Eligible ordered pairs in `unicyclicGraph` (at shortest-walk distance ≥ 4). -/
abbrev unicyclicEligiblePairs {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) :=
  {p : (Σ i, V i) × (Σ i, V i) //
    4 ≤ graphWalkDistance (unicyclicGraph hk root T) p.1 p.2}

/-- End-to-end unicyclic bipartite LP-Q Γ bound: for EVERY even cycle length
`2k` (`k ≥ 2`) and ANY family of finite attached trees `T i` rooted at the
cycle vertices, every nonnegative demand vector on eligible pairs satisfying
all vertex-set cut constraints has shifted-square objective at most `|V|^2`. -/
theorem unicyclic_all_cut_lpq_gamma_bound {k : ℕ} (hk : 2 ≤ k) {V : Fin (2 * k) → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (root : ∀ i, V i) (T : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (T i).Adj]
    (hT : ∀ i, (T i).IsTree)
    [DecidableRel (unicyclicGraph hk root T).Adj]
    (x : unicyclicEligiblePairs hk root T → ℝ)
    (hx : ∀ p, 0 ≤ x p)
    (hcut : ∀ S : Finset (Σ i, V i),
      (∑ p : unicyclicEligiblePairs hk root T,
        (if decide ((p.1.1 ∈ S) ≠ (p.1.2 ∈ S)) then x p else 0)) ≤
          (cutEdgeBoundaryFinset (unicyclicGraph hk root T) S).card) :
    (∑ p : unicyclicEligiblePairs hk root T,
      ((graphWalkDistance (unicyclicGraph hk root T) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) ≤
        (Fintype.card (Σ i, V i) : ℝ) ^ 2 := by
  letI hfin : Fintype (unicyclicEligiblePairs hk root T) := inferInstance
  classical
  let b : ℕ := ∑ i : Fin (2 * k), (T i).edgeFinset.card
  have hN_eq : Fintype.card (Σ i, V i) = b + 2 * k := by
    rw [Fintype.card_sigma]
    have htree : ∀ i : Fin (2 * k), Fintype.card (V i) = (T i).edgeFinset.card + 1 := by
      intro i
      have hpos : 1 ≤ Fintype.card (V i) := by
        have : Nonempty (V i) := ⟨root i⟩
        exact Fintype.card_pos
      have he := (hT i).card_edgeFinset
      omega
    calc
      (∑ i : Fin (2 * k), Fintype.card (V i)) =
          ∑ i : Fin (2 * k), ((T i).edgeFinset.card + 1) :=
        Finset.sum_congr rfl fun i _ => htree i
      _ = (∑ i : Fin (2 * k), (T i).edgeFinset.card) + ∑ _i : Fin (2 * k), 1 :=
        Finset.sum_add_distrib
      _ = b + 2 * k := by simp [b]
  -- Bridge-cut moment bound: ∑ t_p x_p ≤ b
  have ht_moment :
      (∑ p : unicyclicEligiblePairs hk root T,
        (unicyclicBridgeDist root T p.1.1 p.1.2 : ℝ) * x p) ≤ (b : ℝ) := by
    have hsum_cuts :
        (∑ i : Fin (2 * k), ∑ e ∈ (T i).edgeFinset,
          ∑ p : unicyclicEligiblePairs hk root T,
            if decide ((p.1.1 ∈ unicyclicBridgeCut root T i e) ≠
              (p.1.2 ∈ unicyclicBridgeCut root T i e)) then x p else 0) ≤
          ∑ i : Fin (2 * k), ∑ _e ∈ (T i).edgeFinset, (1 : ℝ) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro e he
      have h1 := hcut (unicyclicBridgeCut root T i e)
      have h2 : ((cutEdgeBoundaryFinset (unicyclicGraph hk root T)
          (unicyclicBridgeCut root T i e)).card : ℝ) ≤ 1 := by
        exact_mod_cast unicyclicBridgeCut_boundary_le_one hk root T hT i he
      exact h1.trans h2
    have hswap :
        (∑ i : Fin (2 * k), ∑ e ∈ (T i).edgeFinset,
          ∑ p : unicyclicEligiblePairs hk root T,
            if decide ((p.1.1 ∈ unicyclicBridgeCut root T i e) ≠
              (p.1.2 ∈ unicyclicBridgeCut root T i e)) then x p else 0) =
        ∑ p : unicyclicEligiblePairs hk root T,
          (unicyclicBridgeDist root T p.1.1 p.1.2 : ℝ) * x p := by
      have h1 : ∀ i : Fin (2 * k),
          (∑ e ∈ (T i).edgeFinset, ∑ p : unicyclicEligiblePairs hk root T,
            if decide ((p.1.1 ∈ unicyclicBridgeCut root T i e) ≠
              (p.1.2 ∈ unicyclicBridgeCut root T i e)) then x p else 0) =
          ∑ p : unicyclicEligiblePairs hk root T,
            (((T i).edgeFinset.filter fun e =>
              decide ((p.1.1 ∈ unicyclicBridgeCut root T i e) ≠
                (p.1.2 ∈ unicyclicBridgeCut root T i e))).card : ℝ) * x p := by
        intro i
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p _
      rw [← Finset.sum_mul, ← Nat.cast_sum, unicyclicBridgeCut_separation_count root T hT]
    rw [hswap] at hsum_cuts
    have hrhs : (∑ i : Fin (2 * k), ∑ _e ∈ (T i).edgeFinset, (1 : ℝ)) = (b : ℝ) := by
      simp [b, Nat.cast_sum]
    linarith
  -- Half-cycle moment bound: ∑ r_p x_p ≤ 2k
  have hr_moment :
      (∑ p : unicyclicEligiblePairs hk root T,
        (unicyclicCycleDist p.1.1 p.1.2 : ℝ) * x p) ≤ ((2 * k : ℕ) : ℝ) := by
    have hsum_cuts :
        (∑ j : Fin (2 * k), ∑ p : unicyclicEligiblePairs hk root T,
          if decide ((p.1.1 ∈ unicyclicHalfCycleCut (V := V) j) ≠
            (p.1.2 ∈ unicyclicHalfCycleCut (V := V) j)) then x p else 0) ≤
          ∑ _j : Fin (2 * k), (2 : ℝ) := by
      apply Finset.sum_le_sum; intro j _
      have h1 := hcut (unicyclicHalfCycleCut (V := V) j)
      have h2 : ((cutEdgeBoundaryFinset (unicyclicGraph hk root T)
          (unicyclicHalfCycleCut (V := V) j)).card : ℝ) ≤ 2 := by
        exact_mod_cast unicyclicHalfCycleCut_boundary_le_two hk root T j
      exact h1.trans h2
    have hswap :
        (∑ j : Fin (2 * k), ∑ p : unicyclicEligiblePairs hk root T,
          if decide ((p.1.1 ∈ unicyclicHalfCycleCut (V := V) j) ≠
            (p.1.2 ∈ unicyclicHalfCycleCut (V := V) j)) then x p else 0) =
        2 * ∑ p : unicyclicEligiblePairs hk root T,
          (unicyclicCycleDist p.1.1 p.1.2 : ℝ) * x p := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      have hsep :
          (∑ j : Fin (2 * k),
            if decide ((p.1.1 ∈ unicyclicHalfCycleCut (V := V) j) ≠
              (p.1.2 ∈ unicyclicHalfCycleCut (V := V) j)) then x p else 0) =
          ((Finset.univ.filter fun j : Fin (2 * k) =>
            decide ((p.1.1.1 ∈ halfCycleCut k j) ≠ (p.1.2.1 ∈ halfCycleCut k j))).card : ℝ) * x p := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext j
        simp [unicyclicHalfCycleCut]
      rw [hsep, halfCycleCut_separation_count k hk p.1.1.1 p.1.2.1]
      unfold unicyclicCycleDist
      push_cast
      ring
    rw [hswap] at hsum_cuts
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_cuts
    linarith
  -- Bridge distance ≤ b and cycle distance ≤ k
  have htle : ∀ p : unicyclicEligiblePairs hk root T,
      unicyclicBridgeDist root T p.1.1 p.1.2 ≤ b := by
    intro p
    rw [← unicyclicBridgeCut_separation_count root T hT p.1.1 p.1.2]
    exact Finset.sum_le_sum fun i _ => Finset.card_le_card (Finset.filter_subset _ _)
  have hrle : ∀ p : unicyclicEligiblePairs hk root T,
      unicyclicCycleDist p.1.1 p.1.2 ≤ k :=
    fun p => cyclicDist_le_k k p.1.1.1 p.1.2.1
  have hrew :
      (∑ p : unicyclicEligiblePairs hk root T,
        ((graphWalkDistance (unicyclicGraph hk root T) p.1.1 p.1.2 : ℝ) + 1) ^ 2 * x p) =
      ∑ p : unicyclicEligiblePairs hk root T,
        (((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) + 1) ^ 2 * x p := by
    apply Finset.sum_congr rfl; intro p _
    rw [unicyclic_graphWalkDistance_eq hk root T hT]
  rw [hrew, hN_eq]
  by_cases hk3 : 3 ≤ k
  · -- Longer cycle `L = 2k ≥ 6`: pointwise `(d + 1)^2 ≤ (b + k + 3) * d` and `b + k + 3 ≤ b + 2k`
    let D : ℝ := (b + k : ℕ)
    let N : ℝ := (b + 2 * k : ℕ)
    have hDplus : D + 3 ≤ N := by
      dsimp [D, N]
      exact_mod_cast (show b + k + 3 ≤ b + 2 * k by omega)
    have hmoment :
        (∑ p : unicyclicEligiblePairs hk root T,
          ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) * x p) ≤ N := by
      have hsplit :
          (∑ p : unicyclicEligiblePairs hk root T,
            ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) * x p) =
          (∑ p : unicyclicEligiblePairs hk root T, (unicyclicBridgeDist root T p.1.1 p.1.2 : ℝ) * x p) +
          (∑ p : unicyclicEligiblePairs hk root T, (unicyclicCycleDist p.1.1 p.1.2 : ℝ) * x p) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro p _
        push_cast; ring
      rw [hsplit]
      dsimp [N]
      simpa only [Nat.cast_add] using add_le_add ht_moment hr_moment
    have hpoint : ∀ p : unicyclicEligiblePairs hk root T,
        (((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) + 1) ^ 2 ≤
          (D + 3) * ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) := by
      intro p
      have hlo : (1 : ℝ) ≤ ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) := by
        have h4 := p.2
        rw [unicyclic_graphWalkDistance_eq hk root T hT] at h4
        exact_mod_cast (show 1 ≤ unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 by omega)
      have hhi : ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) ≤ D := by
        dsimp [D]
        have h1 := htle p; have h2 := hrle p
        exact_mod_cast (show unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 ≤ b + k by omega)
      nlinarith
    calc
      (∑ p : unicyclicEligiblePairs hk root T,
          (((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) + 1) ^ 2 * x p) ≤
        ∑ p : unicyclicEligiblePairs hk root T,
          ((D + 3) * ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ)) * x p :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hpoint p) (hx p)
      _ = (D + 3) * ∑ p : unicyclicEligiblePairs hk root T,
            ((unicyclicBridgeDist root T p.1.1 p.1.2 + unicyclicCycleDist p.1.1 p.1.2 : ℕ) : ℝ) * x p := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ (D + 3) * N := mul_le_mul_of_nonneg_left hmoment
          (by have hDnn : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith)
      _ ≤ N ^ 2 := by
        have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith
  · -- `k = 2` (`C_4` with arbitrary attached trees): apply `unicyclic_c4_weighted_shifted_square_bound`!
    have hk2 : k = 2 := by omega
    have hN4 : b + 2 * k = b + 4 := by omega
    rw [hN4]
    have hrle2 : ∀ p : unicyclicEligiblePairs hk root T, unicyclicCycleDist p.1.1 p.1.2 ≤ 2 := by
      intro p
      have h := hrle p
      omega
    have hr4 :
        (∑ p : unicyclicEligiblePairs hk root T,
          (unicyclicCycleDist p.1.1 p.1.2 : ℝ) * x p) ≤ 4 := by
      have h4 : ((2 * k : ℕ) : ℝ) = 4 := by
        have : 2 * k = 4 := by omega
        exact_mod_cast this
      linarith
    exact @unicyclic_c4_weighted_shifted_square_bound _ hfin b x
      (fun p => unicyclicBridgeDist root T p.1.1 p.1.2)
      (fun p => unicyclicCycleDist p.1.1 p.1.2)
      hx hrle2
      (fun p => by have h := p.2; rw [unicyclic_graphWalkDistance_eq hk root T hT] at h; exact h)
      htle ht_moment hr4

end Erdos23
