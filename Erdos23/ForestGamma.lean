module

public import Erdos23.SimpleGraphCut
public import Erdos23.GammaBridge
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos23

/-- The component on the `u` side after deleting the forest edge `{u,v}`. -/
@[expose] noncomputable def forestEdgeComponent
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => (B.deleteEdges {s(u, v)}).Reachable u w)

/-- In an acyclic graph (a forest), deleting a potential edge disconnects the
endpoints of a path between `u` and `v` exactly when that edge belongs to the
path. -/
theorem forest_path_edge_cut_separates_iff
    {V : Type*} [DecidableEq V] (B : SimpleGraph V) (hB : B.IsAcyclic)
    {u v : V} (p : B.Walk u v) (hp : p.IsPath) (e : Sym2 V) :
    ¬ (B.deleteEdges {e}).Reachable u v ↔ e ∈ p.edges := by
  classical
  cases e with
  | h a b =>
    constructor
    · intro hsep
      by_contra he
      apply hsep
      apply (SimpleGraph.reachable_deleteEdges_iff_exists_walk).2
      exact ⟨p, by simpa using he⟩
    · intro he hreach
      obtain ⟨q, hqAvoid⟩ :=
        (SimpleGraph.reachable_deleteEdges_iff_exists_walk).1 hreach
      have hqPath : q.bypass.IsPath := q.bypass_isPath
      have hEq : q.bypass = p := by
        have hsub := hB.subsingleton_path u v
        exact congrArg Subtype.val (hsub.elim ⟨q.bypass, hqPath⟩ ⟨p, hp⟩)
      have he' : s(a, b) ∈ q.bypass.edges := by
        simpa [hEq] using he
      exact hqAvoid (q.edges_bypass_subset_edges he')

/-- In a forest, an edge crosses the component cut obtained by deleting `{u,v}`
exactly when it is `{u,v}`. -/
theorem forest_edge_component_cut_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (hB : B.IsAcyclic) {u v a b : V}
    (huv : B.Adj u v) :
    (B.Adj a b ∧
      ((a ∈ forestEdgeComponent B u v) ≠
        (b ∈ forestEdgeComponent B u v))) ↔ s(a, b) = s(u, v) := by
  classical
  let S := forestEdgeComponent B u v
  have hbr : B.IsBridge s(u, v) :=
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hB) huv
  have hnot : ¬ (B.deleteEdges {s(u, v)}).Reachable u v := by
    simpa [SimpleGraph.isBridge_iff] using hbr
  have huS : u ∈ S := by simp [S, forestEdgeComponent]
  have hvS : v ∉ S := by simp [S, forestEdgeComponent, hnot]
  constructor
  · rintro ⟨hab, hcross⟩
    by_contra hne
    have hnotE : s(a, b) ∉ ({s(u, v)} : Set (Sym2 V)) := by
      simpa using hne
    have habDel : (B.deleteEdges {s(u, v)}).Adj a b := by
      apply (B.deleteEdges {s(u, v)}).mem_edgeSet.mp
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact (Set.mem_sdiff _).2 ⟨B.mem_edgeSet.mpr hab, hnotE⟩
    have heqMem : (a ∈ S) = (b ∈ S) := by
      by_cases ha : a ∈ S
      · have hreachA : (B.deleteEdges {s(u, v)}).Reachable u a := by
          simpa [S, forestEdgeComponent] using ha
        have hreachB := hreachA.trans habDel.reachable
        have hb : b ∈ S := by
          simpa [S, forestEdgeComponent] using hreachB
        simp [ha, hb]
      · by_cases hb : b ∈ S
        · have hreachB : (B.deleteEdges {s(u, v)}).Reachable u b := by
            simpa [S, forestEdgeComponent] using hb
          have hreachA := hreachB.trans habDel.symm.reachable
          have ha' : a ∈ S := by
            simpa [S, forestEdgeComponent] using hreachA
          exact False.elim (ha ha')
        · simp [ha, hb]
    exact hcross heqMem
  · intro he
    rcases (Sym2.eq_iff).mp he with h | h
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨huv, ?_⟩
      change (a ∈ S) ≠ (b ∈ S)
      intro heq
      exact hvS (heq.mp huS)
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨B.symm.symm _ _ huv, ?_⟩
      change (a ∈ S) ≠ (b ∈ S)
      intro heq
      exact hvS (heq.mpr huS)

/-- For two reachable vertices in a forest, the component cut of an edge `{u,v}`
separates them exactly when deleting `{u,v}` disconnects them. -/
theorem forest_edge_component_separates_iff_delete_unreachable
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (_hB : B.IsAcyclic) {u v a b : V}
    (hab : B.Reachable a b) :
    ((a ∈ forestEdgeComponent B u v) ≠
      (b ∈ forestEdgeComponent B u v)) ↔
        ¬ (B.deleteEdges {s(u, v)}).Reachable a b := by
  classical
  let S := forestEdgeComponent B u v
  constructor
  · intro hsep hreach
    have hsame : (a ∈ S) = (b ∈ S) := by
      apply propext
      constructor
      · intro ha
        have hUa : (B.deleteEdges {s(u, v)}).Reachable u a := by
          simpa [S, forestEdgeComponent] using ha
        simpa [S, forestEdgeComponent] using hUa.trans hreach
      · intro hb
        have hUb : (B.deleteEdges {s(u, v)}).Reachable u b := by
          simpa [S, forestEdgeComponent] using hb
        simpa [S, forestEdgeComponent] using hUb.trans hreach.symm
    exact hsep hsame
  · intro hnotReach
    by_contra hsame
    have hsame' : (a ∈ S) = (b ∈ S) := hsame
    by_cases ha : a ∈ S
    · have hb : b ∈ S := hsame'.mp ha
      have hUa : (B.deleteEdges {s(u, v)}).Reachable u a := by
        simpa [S, forestEdgeComponent] using ha
      have hUb : (B.deleteEdges {s(u, v)}).Reachable u b := by
        simpa [S, forestEdgeComponent] using hb
      exact hnotReach (hUa.symm.trans hUb)
    · have hb : b ∉ S := fun hb => ha (hsame'.mpr hb)
      have hUa : ¬ (B.deleteEdges {s(u, v)}).Reachable u a := by
        simpa [S, forestEdgeComponent] using ha
      have hUb : ¬ (B.deleteEdges {s(u, v)}).Reachable u b := by
        simpa [S, forestEdgeComponent] using hb
      obtain ⟨w⟩ := hab
      let p := w.toPath
      have hUa' : ¬ (B.deleteEdges {s(v, u)}).Reachable a u := by
        intro h
        apply hUa
        simpa [Sym2.eq_swap] using h.symm
      have hUb' : ¬ (B.deleteEdges {s(v, u)}).Reachable b u := by
        intro h
        apply hUb
        simpa [Sym2.eq_swap] using h.symm
      have havoid' : s(v, u) ∉ p.val.edges :=
        p.property.isTrail.notMem_edges_of_not_reachable hUa' hUb'
      have havoid : s(u, v) ∉ p.val.edges := by
        simpa [Sym2.eq_swap] using havoid'
      exact hnotReach
        ((SimpleGraph.reachable_deleteEdges_iff_exists_walk).2 ⟨p.val, havoid⟩)

/-- Every finite forest on `V` has at most `|V| - 1` edges. -/
theorem forest_card_edgeFinset_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) [DecidableRel B.Adj] (hB : B.IsAcyclic) :
    B.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  have hrec : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsAcyclic → Fintype.card W = n → H.edgeFinset.card ≤ n - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H _ hH hcard
      by_cases hE : H.edgeFinset.card = 0
      · omega
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hE)
        obtain ⟨u, v⟩ := e
        have huv : H.Adj u v := by
          simpa [SimpleGraph.mem_edgeFinset] using he
        let S := forestEdgeComponent H u v
        have hbr : H.IsBridge s(u, v) :=
          (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hH) huv
        have hnot : ¬ (H.deleteEdges {s(u, v)}).Reachable u v := by
          simpa [SimpleGraph.isBridge_iff] using hbr
        have huS : u ∈ S := by simp [S, forestEdgeComponent]
        have hvS : v ∉ S := by simp [S, forestEdgeComponent, hnot]
        let A := {w : W // w ∈ S}
        let C := {w : W // w ∉ S}
        let HA : SimpleGraph A := H.induce {w : W | w ∈ S}
        let HC : SimpleGraph C := H.induce {w : W | w ∉ S}
        have hHA : HA.IsAcyclic := by
          intro x c hc
          exact hH (c.map (SimpleGraph.Embedding.induce (G := H) {w : W | w ∈ S}).toHom)
            (hc.map (SimpleGraph.Embedding.induce (G := H) {w : W | w ∈ S}).injective)
        have hHC : HC.IsAcyclic := by
          intro x c hc
          exact hH (c.map (SimpleGraph.Embedding.induce (G := H) {w : W | w ∉ S}).toHom)
            (hc.map (SimpleGraph.Embedding.induce (G := H) {w : W | w ∉ S}).injective)
        have hcardA_pos : 1 ≤ Fintype.card A := by
          have : Nonempty A := ⟨⟨u, huS⟩⟩
          exact Fintype.card_pos
        have hcardC_pos : 1 ≤ Fintype.card C := by
          have : Nonempty C := ⟨⟨v, hvS⟩⟩
          exact Fintype.card_pos
        have hsum_card : Fintype.card A + Fintype.card C = n := by
          have hc1 : Fintype.card C = Fintype.card W - Fintype.card A := by
            simp [A, C, Fintype.card_subtype_compl]
          have hle : Fintype.card A ≤ Fintype.card W := Fintype.card_subtype_le _
          omega
        have hEA : HA.edgeFinset.card ≤ Fintype.card A - 1 :=
          ih (Fintype.card A) (by omega) A HA hHA rfl
        have hEC : HC.edgeFinset.card ≤ Fintype.card C - 1 :=
          ih (Fintype.card C) (by omega) C HC hHC rfl
        -- Partition H.edgeFinset into edges inside S, inside Sᶜ, and crossing S (which is {s(u,v)})
        let EA : Finset (Sym2 W) := H.edgeFinset.filter (fun x =>
          Sym2.lift ⟨fun a b => a ∈ S ∧ b ∈ S, fun a b => by simp [and_comm]⟩ x)
        let EC : Finset (Sym2 W) := H.edgeFinset.filter (fun x =>
          Sym2.lift ⟨fun a b => a ∉ S ∧ b ∉ S, fun a b => by simp [and_comm]⟩ x)
        have hsub_union : H.edgeFinset ⊆ EA ∪ EC ∪ {s(u, v)} := by
          intro x hx
          obtain ⟨a, b⟩ := x
          have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using hx
          by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hx, by simp [ha, hb]⟩))
          · have hcross : (a ∈ S) ≠ (b ∈ S) := by simp [ha, hb]
            have heq := (forest_edge_component_cut_iff H hH huv).mp ⟨hab, hcross⟩
            exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
          · have hcross : (a ∈ S) ≠ (b ∈ S) := by simp [ha, hb]
            have heq := (forest_edge_component_cut_iff H hH huv).mp ⟨hab, hcross⟩
            exact Finset.mem_union_right _ (Finset.mem_singleton.mpr heq)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hx, by simp [ha, hb]⟩))
        have hEA_le : EA.card ≤ HA.edgeFinset.card := by
          refine Finset.card_le_card_of_injOn
            (fun x => Sym2.map (fun w => if hw : w ∈ S then (⟨w, hw⟩ : A) else ⟨u, huS⟩) x)
            ?_ ?_
          · intro x hx
            obtain ⟨a, b⟩ := x
            obtain ⟨hxE, habS⟩ := Finset.mem_filter.mp hx
            have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using hxE
            have ⟨ha, hb⟩ : a ∈ S ∧ b ∈ S := by simpa using habS
            simp [HA, ha, hb, hab]
          · intro x hx y hy hxy
            obtain ⟨a, b⟩ := x
            obtain ⟨c, d⟩ := y
            have ⟨ha, hb⟩ : a ∈ S ∧ b ∈ S := by simpa using (Finset.mem_filter.mp hx).2
            have ⟨hc, hd⟩ : c ∈ S ∧ d ∈ S := by simpa using (Finset.mem_filter.mp hy).2
            simp only [Sym2.map_mk, ha, hb, hc, hd, dite_true, Sym2.eq_iff] at hxy ⊢
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        have hEC_le : EC.card ≤ HC.edgeFinset.card := by
          refine Finset.card_le_card_of_injOn
            (fun x => Sym2.map (fun w => if hw : w ∉ S then (⟨w, hw⟩ : C) else ⟨v, hvS⟩) x)
            ?_ ?_
          · intro x hx
            obtain ⟨a, b⟩ := x
            obtain ⟨hxE, habS⟩ := Finset.mem_filter.mp hx
            have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using hxE
            have ⟨ha, hb⟩ : a ∉ S ∧ b ∉ S := by simpa using habS
            simp [HC, ha, hb, hab]
          · intro x hx y hy hxy
            obtain ⟨a, b⟩ := x
            obtain ⟨c, d⟩ := y
            have ⟨ha, hb⟩ : a ∉ S ∧ b ∉ S := by simpa using (Finset.mem_filter.mp hx).2
            have ⟨hc, hd⟩ : c ∉ S ∧ d ∉ S := by simpa using (Finset.mem_filter.mp hy).2
            simp only [Sym2.map_mk, ha, hb, hc, hd, not_false_eq_true, dite_true, Sym2.eq_iff] at hxy ⊢
            rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        have hcard_le : H.edgeFinset.card ≤ EA.card + EC.card + 1 := by
          have h1 := Finset.card_le_card hsub_union
          have h2 := Finset.card_union_le (EA ∪ EC) {s(u, v)}
          have h3 := Finset.card_union_le EA EC
          simp only [Finset.card_singleton] at h2
          omega
        omega
  -- Transport along Fintype.equivFin V to work in Type 0
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := B.map eV.toEmbedding
  have hH : H.IsAcyclic := by
    intro x c hc
    let c' := c.map (SimpleGraph.Iso.map eV B).symm.toHom
    exact hB c' (hc.map (SimpleGraph.Iso.map eV B).symm.injective)
  have hcardE : B.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_bij (fun x _ => Sym2.map eV x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨a, b⟩ := x
      have hab : B.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using hx
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (B.map eV.toEmbedding).Adj (eV a) (eV b)
      exact ⟨eV.injective.ne (B.ne_of_adj hab), a, b, hab, rfl, rfl⟩
    · intro x _ y _ hxy
      exact Sym2.map.injective eV.injective hxy
    · intro y hy
      obtain ⟨a, b⟩ := y
      have hab : H.Adj a b := by simpa [SimpleGraph.mem_edgeFinset] using hy
      obtain ⟨_, u, v, huv, rfl, rfl⟩ := hab
      exact ⟨s(u, v), by simpa [SimpleGraph.mem_edgeFinset] using huv, rfl⟩
  rw [hcardE]
  exact hrec (Fintype.card V) (Fin (Fintype.card V)) H hH (Fintype.card_fin _)

/-- In an acyclic graph, the unique path between reachable vertices `u` and `v`
has length equal to `graphWalkDistance B u v`. -/
theorem forest_path_length_eq_graphWalkDistance
    {V : Type*} (B : SimpleGraph V) (hB : B.IsAcyclic)
    {u v : V} (p : B.Walk u v) (hp : p.IsPath) :
    p.length = graphWalkDistance B u v := by
  classical
  have hconn : Nonempty (B.Walk u v) := ⟨p⟩
  rw [graphWalkDistance, dite_eq_left hconn]
  obtain ⟨q, hq⟩ := exists_walk_attaining_shortestWalkLength B u v hconn
  have hqPath : q.bypass.IsPath := q.bypass_isPath
  have hEq : q.bypass = p := by
    have hsub := hB.subsingleton_path u v
    exact congrArg Subtype.val (hsub.elim ⟨q.bypass, hqPath⟩ ⟨p, hp⟩)
  have hle1 : shortestWalkLength B u v hconn ≤ p.length :=
    shortestWalkLength_le_length B p
  have hle2 : p.length ≤ shortestWalkLength B u v hconn := by
    calc
      p.length = q.bypass.length := congrArg SimpleGraph.Walk.length hEq.symm
      _ ≤ q.length := q.length_bypass_le_length
      _ = shortestWalkLength B u v hconn := hq
  exact le_antisymm hle2 hle1

/-- End-to-end forest Γ bound: if a triangle-free finite simple graph `G` has a
maximum cut whose crossing-edge subgraph `cutSubgraph G side` is acyclic (a
forest), then the actual cut-subgraph Γ sum is at most `|V|^2`. -/
theorem forest_max_cut_gamma_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (hForest : (cutSubgraph G side).IsAcyclic) :
    (∑ e ∈ (uncutSubgraph G side).edgeFinset,
      ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2) ≤
        (Fintype.card V : ℝ) ^ 2 := by
  classical
  by_cases hN : 2 ≤ Fintype.card V
  · let B := cutSubgraph G side
    let M := (uncutSubgraph G side).edgeFinset
    let sep : Sym2 V → {e // e ∈ M} → Bool := fun f p =>
      pairSeparatedBy (forestEdgeComponent B f.out.1 f.out.2) p.val
    have hCuts : B.edgeFinset.card ≤ Fintype.card V - 1 :=
      forest_card_edgeFinset_le B hForest
    have hdist : ∀ p : {e // e ∈ M},
        cutSubgraphDistance G side p.val = cutFinsetDistance B.edgeFinset sep p := by
      intro p
      rcases p with ⟨e, he⟩
      obtain ⟨u, v⟩ := e
      have he' : G.Adj u v ∧ side u = side v := by
        have hm := he
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hm
        simpa [uncutSubgraph] using hm
      have hconn : Nonempty (B.Walk u v) :=
        maximum_cut_uncut_edge_connected_in_cutSubgraph G side hMax he'.1 he'.2
      have hreach : B.Reachable u v := hconn
      obtain ⟨w⟩ := hconn
      let path := w.toPath
      have hlen : path.val.length = cutSubgraphDistance G side s(u, v) := by
        rw [cutSubgraphDistance, Sym2.lift_mk]
        exact forest_path_length_eq_graphWalkDistance B hForest path.val path.property
      have hset : B.edgeFinset.filter (fun f => sep f ⟨s(u, v), he⟩) =
          path.val.edges.toFinset := by
        ext f
        simp only [Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨_, hsepBool⟩
          have hsep : (u ∈ forestEdgeComponent B f.out.1 f.out.2) ≠
              (v ∈ forestEdgeComponent B f.out.1 f.out.2) := by
            simpa [sep, pairSeparatedBy, Sym2.lift_mk] using hsepBool
          have hnotReach :=
            (forest_edge_component_separates_iff_delete_unreachable B hForest hreach).mp hsep
          have hnotReach' : ¬ (B.deleteEdges {f}).Reachable u v := by
            simpa [f.out_eq] using hnotReach
          exact (forest_path_edge_cut_separates_iff B hForest path.val path.property f).mp hnotReach'
        · intro hfPath
          have hnotReach : ¬ (B.deleteEdges {f}).Reachable u v :=
            (forest_path_edge_cut_separates_iff B hForest path.val path.property f).mpr hfPath
          have hnotReach' : ¬ (B.deleteEdges {s(f.out.1, f.out.2)}).Reachable u v := by
            simpa [f.out_eq] using hnotReach
          have hsep :=
            (forest_edge_component_separates_iff_delete_unreachable B hForest hreach).mpr hnotReach'
          have hfFin : f ∈ B.edgeFinset := by
            simpa [SimpleGraph.mem_edgeFinset] using path.val.edges_subset_edgeSet hfPath
          refine ⟨hfFin, ?_⟩
          simpa [sep, pairSeparatedBy, Sym2.lift_mk] using hsep
      calc
        cutSubgraphDistance G side s(u, v) = path.val.length := hlen.symm
        _ = path.val.edges.length := by simp
        _ = path.val.edges.toFinset.card := (List.toFinset_card_of_nodup path.property.edges_nodup).symm
        _ = (B.edgeFinset.filter (fun f => sep f ⟨s(u, v), he⟩)).card := by rw [hset]
        _ = cutFinsetDistance B.edgeFinset sep ⟨s(u, v), he⟩ := rfl
    have hcut : ∀ f ∈ B.edgeFinset,
        (∑ p : {e // e ∈ M}, (if sep f p then (1 : ℝ) else 0)) ≤ 1 := by
      intro f hf
      let S := forestEdgeComponent B f.out.1 f.out.2
      have hfAdj : B.Adj f.out.1 f.out.2 := by
        have hm : f ∈ B.edgeSet := by simpa [SimpleGraph.mem_edgeFinset] using hf
        have hm' : s(f.out.1, f.out.2) ∈ B.edgeSet := by simpa [f.out_eq] using hm
        exact B.mem_edgeSet.mp hm'
      have hcutBound : (cutBoundarySubgraph G side S).edgeFinset = {f} := by
        ext x
        obtain ⟨a, b⟩ := x
        have hfOut : s(f.out.1, f.out.2) = f := f.out_eq
        have hiff := forest_edge_component_cut_iff B hForest hfAdj (a := a) (b := b)
        rw [hfOut] at hiff
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton]
        simpa [cutBoundarySubgraph, B, cutSubgraph, S, and_assoc] using hiff
      have huncutCard : (uncutBoundarySubgraph G side S).edgeFinset.card ≤ 1 := by
        have h := maximum_cut_undirected_boundary_constraint G side hMax S
        rw [hcutBound, Finset.card_singleton] at h
        exact h
      have hsum :
          (∑ p : {e // e ∈ M}, (if sep f p then (1 : ℝ) else 0)) =
            ((uncutBoundarySubgraph G side S).edgeFinset.card : ℝ) := by
        rw [uncutBoundary_edgeFinset_eq_filter]
        have h1 : (∑ p : {e // e ∈ M}, (if sep f p then (1 : ℝ) else 0)) =
            ∑ e ∈ M, (if pairSeparatedBy S e then (1 : ℝ) else 0) := by
          simpa [sep, S] using
            (Finset.sum_coe_sort M (fun e => if pairSeparatedBy S e then (1 : ℝ) else 0))
        rw [h1]
        simp [M]
      rw [hsum]
      exact_mod_cast huncutCard
    have hdpos : ∀ p : {e // e ∈ M}, 1 ≤ cutSubgraphDistance G side p.val := by
      intro p
      have h4 := maximum_cut_cutSubgraphDistance_ge_four G hTriangle side hMax p.property
      omega
    have hdupper : ∀ p : {e // e ∈ M}, cutSubgraphDistance G side p.val ≤ Fintype.card V - 1 := by
      intro p
      rw [hdist p]
      exact (cutFinsetDistance_le_card B.edgeFinset sep p).trans hCuts
    have hgamma := gamma_bound_of_unit_cut_finset
      B.edgeFinset sep (fun _ => (1 : ℝ)) (fun p => cutSubgraphDistance G side p.val)
      (Fintype.card V) hN (fun _ => zero_le_one) hdpos hdupper hdist hCuts hcut
    have hrew :
        (∑ p : {e // e ∈ M}, ((cutSubgraphDistance G side p.val : ℝ) + 1) ^ 2 * 1) =
          ∑ e ∈ M, ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2 := by
      simp only [mul_one]
      exact Finset.sum_coe_sort M (fun e => ((cutSubgraphDistance G side e : ℝ) + 1) ^ 2)
    rw [hrew] at hgamma
    exact hgamma
  · have hMempty : (uncutSubgraph G side).edgeFinset = ∅ := by
      ext e
      obtain ⟨u, v⟩ := e
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.notMem_empty,
        iff_false]
      intro huv
      have hne : u ≠ v := (uncutSubgraph G side).ne_of_adj huv
      have h2 : 2 ≤ Fintype.card V := by
        have hsub : ({u, v} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        rw [Finset.card_pair hne] at hsub
        exact hsub
      exact hN h2
    rw [hMempty, Finset.sum_empty]
    positivity

/-- End-to-end Erdős #23 theorem for triangle-free graphs whose maximum cut
induces a forest: deleting the uncut edges leaves a bipartite graph and removes
at most `|V|^2 / 25` edges. -/
theorem exists_bipartizing_deletion_of_forest_max_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False)
    (side : V → Bool)
    (hMax : ∀ side' : V → Bool,
      cutCount (directedEdges G) side' ≤ cutCount (directedEdges G) side)
    (hForest : (cutSubgraph G side).IsAcyclic) :
    ∃ S : Finset (Sym2 V),
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      (G.deleteEdges (S : Set (Sym2 V))).IsBipartite :=
  exists_bipartizing_deletion_of_cutSubgraphGamma_bound
    G hTriangle side (Fintype.card V) hMax
    (forest_max_cut_gamma_bound G hTriangle side hMax hForest)

end Erdos23
