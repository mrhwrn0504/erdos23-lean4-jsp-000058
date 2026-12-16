module

public import Erdos23.Blowup
public import Erdos23.ClebschGraph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Erdos23

/-- The 8-vertex 3-regular triangle-free Andrásfai graph `Γ_3` (Möbius ladder
`V_8`), where `u` and `v` are adjacent iff `(v - u) mod 8 ∈ {1, 4, 7}`.
Not `C_5`-homomorphic, `δ(Γ_3) = 3 = (3/8)|V|`. -/
@[expose] def andrasfai3Adj (u v : Fin 8) : Bool :=
  let d := (v.val + 8 - u.val) % 8
  d == 1 || d == 4 || d == 7

@[expose] def andrasfai3Graph : SimpleGraph (Fin 8) where
  Adj u v := andrasfai3Adj u v = true
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

instance andrasfai3DecidableRel : DecidableRel andrasfai3Graph.Adj :=
  fun u v => inferInstanceAs (Decidable (andrasfai3Adj u v = true))

theorem andrasfai3_triangleFree :
    ∀ a b c : Fin 8, andrasfai3Graph.Adj a b → andrasfai3Graph.Adj b c →
      andrasfai3Graph.Adj c a → False := by
  decide

theorem andrasfai3_directedEdges_eq :
    directedEdges andrasfai3Graph =
      Finset.univ.filter (fun p : Fin 8 × Fin 8 => andrasfai3Adj p.1 p.2 = true) := by
  ext p
  rw [mem_directedEdges_iff, Finset.mem_filter]
  simp [andrasfai3Graph]

def andrasfai3Cut (u : Fin 8) : Bool :=
  u.val == 0 || u.val == 2 || u.val == 5 || u.val == 7

theorem andrasfai3_cut_uncut_directed :
    uncutCount (directedEdges andrasfai3Graph) andrasfai3Cut = 4 := by
  rw [andrasfai3_directedEdges_eq]
  decide

/-- `Γ_3` admits a 2-edge bipartizing deletion (`2/64 = 1/32 < 1/25`). -/
theorem andrasfai3_bipartizing_deletion :
    ∃ S : Finset (Sym2 (Fin 8)),
      (andrasfai3Graph.deleteEdges (S : Set (Sym2 (Fin 8)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 8) : ℚ) ^ 2 / 25 := by
  classical
  refine ⟨(uncutSubgraph andrasfai3Graph andrasfai3Cut).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph andrasfai3Graph andrasfai3Cut).edgeFinset : Finset (Sym2 (Fin 8))) :
        Set (Sym2 (Fin 8))) = (uncutSubgraph andrasfai3Graph andrasfai3Cut).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite andrasfai3Graph andrasfai3Cut
  · have h := directed_uncut_count_eq_two_mul_undirected andrasfai3Graph andrasfai3Cut
    rw [andrasfai3_cut_uncut_directed] at h
    have h2 : (uncutSubgraph andrasfai3Graph andrasfai3Cut).edgeFinset.card = 2 := by omega
    rw [h2, Fintype.card_fin]; norm_num

/-- Every nonempty uniform blow-up of the Andrásfai graph `Γ_3` satisfies
Erdős #23 unconditionally. -/
theorem andrasfai3_uniform_blowup_erdos23
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] :
    ∃ S : Finset (Sym2 (Fin 8 × T)),
      ((blowupGraph (T := T) andrasfai3Graph).deleteEdges (S : Set (Sym2 (Fin 8 × T)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 8 × T) : ℚ) ^ 2 / 25 :=
  (blowup_bipartizing_deletion_iff (T := T) andrasfai3Graph).mpr andrasfai3_bipartizing_deletion

/-- The 10-vertex 3-regular girth-5 Petersen graph (non-`C_5`-homomorphic,
sits inside Balogh–Clemen–Lidický's open mid-density band at `d = 0.3000`,
and achieves exact equality `1/50` for Erdős's Sparse-Half Conjecture). -/
@[expose] def petersenAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  if a < 5 && b < 5 then
    ((b + 5 - a) % 5 == 1) || ((a + 5 - b) % 5 == 1)
  else if a ≥ 5 && b ≥ 5 then
    let a' := a - 5
    let b' := b - 5
    ((b' + 5 - a') % 5 == 2) || ((a' + 5 - b') % 5 == 2)
  else if a < 5 then b == a + 5
  else a == b + 5

@[expose] def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdj u v = true
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

instance petersenDecidableRel : DecidableRel petersenGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (petersenAdj u v = true))

theorem petersen_triangleFree :
    ∀ a b c : Fin 10, petersenGraph.Adj a b → petersenGraph.Adj b c →
      petersenGraph.Adj c a → False := by
  decide

theorem petersen_directedEdges_eq :
    directedEdges petersenGraph =
      Finset.univ.filter (fun p : Fin 10 × Fin 10 => petersenAdj p.1 p.2 = true) := by
  ext p
  rw [mem_directedEdges_iff, Finset.mem_filter]
  simp [petersenGraph]

def petersenCut (u : Fin 10) : Bool :=
  u.val == 0 || u.val == 2 || u.val == 8 || u.val == 9

theorem petersen_cut_uncut_directed :
    uncutCount (directedEdges petersenGraph) petersenCut = 6 := by
  rw [petersen_directedEdges_eq]
  decide

/-- The Petersen graph admits a 3-edge bipartizing deletion (`3/100 < 1/25`). -/
theorem petersen_bipartizing_deletion :
    ∃ S : Finset (Sym2 (Fin 10)),
      (petersenGraph.deleteEdges (S : Set (Sym2 (Fin 10)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 10) : ℚ) ^ 2 / 25 := by
  classical
  refine ⟨(uncutSubgraph petersenGraph petersenCut).edgeFinset, ?_, ?_⟩
  · have h : (((uncutSubgraph petersenGraph petersenCut).edgeFinset : Finset (Sym2 (Fin 10))) :
        Set (Sym2 (Fin 10))) = (uncutSubgraph petersenGraph petersenCut).edgeSet := by simp
    rw [h, delete_uncutSubgraph_eq_cutSubgraph]
    exact cutSubgraph_isBipartite petersenGraph petersenCut
  · have h := directed_uncut_count_eq_two_mul_undirected petersenGraph petersenCut
    rw [petersen_cut_uncut_directed] at h
    have h3 : (uncutSubgraph petersenGraph petersenCut).edgeFinset.card = 3 := by omega
    rw [h3, Fintype.card_fin]; norm_num

/-- Every nonempty uniform blow-up of the Petersen graph satisfies Erdős #23
unconditionally. -/
theorem petersen_uniform_blowup_erdos23
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] :
    ∃ S : Finset (Sym2 (Fin 10 × T)),
      ((blowupGraph (T := T) petersenGraph).deleteEdges (S : Set (Sym2 (Fin 10 × T)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 10 × T) : ℚ) ^ 2 / 25 :=
  (blowup_bipartizing_deletion_iff (T := T) petersenGraph).mpr petersen_bipartizing_deletion

/-- Every nonempty uniform blow-up of the 16-vertex Clebsch barrier graph
satisfies Erdős #23 unconditionally. -/
theorem clebsch_uniform_blowup_erdos23
    {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] :
    ∃ S : Finset (Sym2 (Fin 16 × T)),
      ((blowupGraph (T := T) clebschGraph).deleteEdges (S : Set (Sym2 (Fin 16 × T)))).IsBipartite ∧
      (S.card : ℚ) ≤ (Fintype.card (Fin 16 × T) : ℚ) ^ 2 / 25 := by
  refine (blowup_bipartizing_deletion_iff (T := T) clebschGraph).mpr ?_
  obtain ⟨S, hBip, _, hlt⟩ := clebschGraph_bipartizing_deletion_eight
  exact ⟨S, hBip, le_of_lt hlt⟩

end Erdos23