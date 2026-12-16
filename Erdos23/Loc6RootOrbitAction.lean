import Erdos23.Loc6RootOrbit
import Mathlib.GroupTheory.GroupAction.Quotient

namespace Erdos23

/-- Boolean adjacency matrices on the six labeled vertices. -/
abbrev Loc6AdjMatrix := Loc6Vertex → Loc6Vertex → Bool

/-- Relabeling acts on adjacency matrices by precomposing with the inverse. -/
instance : MulAction (Equiv.Perm Loc6Vertex) Loc6AdjMatrix where
  smul p A := fun u v => A (p.symm u) (p.symm v)
  one_smul A := by
    ext u v
    change A ((Equiv.refl Loc6Vertex).symm u)
      ((Equiv.refl Loc6Vertex).symm v) = A u v
    rfl
  mul_smul p q A := by
    ext u v
    change A ((p * q).symm u) ((p * q).symm v) =
      A (q.symm (p.symm u)) (q.symm (p.symm v))
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_trans_apply]

/-- The number of vertex permutations fixing a representative's adjacency matrix. -/
def loc6MatrixAutCount (r : Loc6RootId) : Nat :=
  Fintype.card
    {p : Equiv.Perm Loc6Vertex // p • loc6RootAdj r = loc6RootAdj r}

set_option maxHeartbeats 0 in
theorem loc6_matrix_aut_counts_match_table (r : Loc6RootId) :
    loc6MatrixAutCount r = loc6RootAutCountTable[r.val]! := by
  fin_cases r <;> decide +kernel

theorem loc6_matrix_stabilizer_card_eq_aut_count (r : Loc6RootId) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm Loc6Vertex) (loc6RootAdj r)) =
      loc6MatrixAutCount r := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _)
    (by intro p; simp [MulAction.mem_stabilizer_iff])

noncomputable def loc6RootOrbitFintype (r : Loc6RootId) :
    Fintype (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)) :=
  (Set.finite_univ.subset (Set.subset_univ _)).fintype

/-- Orbit-stabilizer gives the exact size of each root's adjacency-matrix orbit. -/
theorem loc6_root_matrix_orbit_card (r : Loc6RootId) :
    @Fintype.card (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r))
      (loc6RootOrbitFintype r) = 720 / loc6MatrixAutCount r := by
  letI : Fintype (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)) :=
    loc6RootOrbitFintype r
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (Equiv.Perm Loc6Vertex) (loc6RootAdj r)
  rw [loc6_matrix_stabilizer_card_eq_aut_count] at h
  have hgroup : Fintype.card (Equiv.Perm Loc6Vertex) = 720 := by
    rw [Fintype.card_perm]
    decide
  rw [hgroup] at h
  have hpos : 0 < loc6MatrixAutCount r := by
    unfold loc6MatrixAutCount
    exact Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩
  have hdiv : loc6MatrixAutCount r ∣ 720 := by
    refine ⟨@Fintype.card _ (loc6RootOrbitFintype r), ?_⟩
    simpa [Nat.mul_comm] using h.symm
  exact (Nat.eq_div_iff_mul_eq_left (by omega) hdiv).2 h.symm

noncomputable def loc6RootMatrixOrbitCard (r : Loc6RootId) : Nat :=
  @Fintype.card (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r))
    (loc6RootOrbitFintype r)

theorem loc6_root_matrix_orbit_card_eq_candidate (r : Loc6RootId) :
    loc6RootMatrixOrbitCard r = 720 / loc6RootAutCountTable[r.val]! := by
  rw [loc6RootMatrixOrbitCard, loc6_root_matrix_orbit_card,
    loc6_matrix_aut_counts_match_table]

/-- The 38 actual matrix-orbit sizes sum to the total number of triangle-free
six-vertex masks. Orbit disjointness and coverage are separate obligations. -/
theorem loc6_root_matrix_orbit_card_sum :
    (∑ r : Loc6RootId, loc6RootMatrixOrbitCard r) = 5789 := by
  calc
    _ = ∑ r : Loc6RootId, 720 / loc6RootAutCountTable[r.val]! := by
      apply Finset.sum_congr rfl
      intro r hr
      exact loc6_root_matrix_orbit_card_eq_candidate r
    _ = 5789 := loc6_root_orbit_size_candidate_sum

/-- A matrix in two root orbits would give an isomorphism between the two
stored root graphs; their already-proved signatures rule this out. -/
theorem loc6_root_matrix_orbits_pairwise_disjoint (r s : Loc6RootId)
    (hne : r ≠ s) :
    Disjoint (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r))
      (MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj s)) := by
  apply Set.disjoint_left.mpr
  intro A hA hA'
  rcases MulAction.mem_orbit_iff.mp hA with ⟨p, hp⟩
  rcases MulAction.mem_orbit_iff.mp hA' with ⟨q, hq⟩
  have hrel : (q⁻¹ * p) • loc6RootAdj r = loc6RootAdj s := by
    calc
      (q⁻¹ * p) • loc6RootAdj r = q⁻¹ • (p • loc6RootAdj r) := by
        rw [mul_smul]
      _ = q⁻¹ • A := by rw [hp]
      _ = q⁻¹ • (q • loc6RootAdj s) := by rw [← hq]
      _ = loc6RootAdj s := by simp
  exact loc6_root_graphs_pairwise_nonisomorphic r s hne
    (by
      refine ⟨{
        toEquiv := q⁻¹ * p
        map_rel_iff' := ?_}⟩
      intro u v
      change loc6RootAdj s ((q⁻¹ * p) u) ((q⁻¹ * p) v) = true ↔
        loc6RootAdj r u v = true
      have heq : loc6RootAdj r u v =
          loc6RootAdj s ((q⁻¹ * p) u) ((q⁻¹ * p) v) := by
        have hh := congrArg
          (fun f : Loc6AdjMatrix => f ((q⁻¹ * p) u) ((q⁻¹ * p) v)) hrel
        change loc6RootAdj r ((q⁻¹ * p).symm ((q⁻¹ * p) u))
          ((q⁻¹ * p).symm ((q⁻¹ * p) v)) =
          loc6RootAdj s ((q⁻¹ * p) u) ((q⁻¹ * p) v) at hh
        simpa [Equiv.Perm.mul_def, Equiv.symm_trans, Equiv.trans_apply,
          Equiv.Perm.inv_def] using hh
      exact (iff_of_eq (congrArg (fun b : Bool => b = true) heq)).symm)

/-- Encoding a relabeled root matrix as a 15-bit mask agrees with relabeling
the encoded root mask (with the inverse permutation dictated by the matrix
action convention). -/
theorem loc6_root_matrix_action_mask_eq_relabel (r : Loc6RootId)
    (p : Equiv.Perm Loc6Vertex) :
    loc6MaskFromAdj (p • loc6RootAdj r) =
      loc6RelabelMask (loc6RootMask r) p.symm := by
  change loc6MaskFromAdj
      (fun i j => loc6RootAdj r (p.symm i) (p.symm j)) = _
  unfold loc6RelabelMask
  apply congrArg loc6MaskFromAdj
  funext i j
  exact (loc6_root_mask_decodes_adjacency r (p.symm i) (p.symm j)).symm

/-- Every matrix in a stored root's adjacency-matrix orbit encodes to a mask
in the corresponding mask-relabeling orbit. -/
theorem loc6_root_matrix_orbit_mask_mem_relabel_orbit (r : Loc6RootId)
    (A : Loc6AdjMatrix)
    (hA : A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)) :
    ∃ p : Equiv.Perm Loc6Vertex,
      loc6MaskFromAdj A = loc6RelabelMask (loc6RootMask r) p := by
  rcases MulAction.mem_orbit_iff.mp hA with ⟨p, hp⟩
  refine ⟨p.symm, ?_⟩
  rw [← hp, loc6_root_matrix_action_mask_eq_relabel]

/-- The disjoint union of the 38 actual root matrix orbits has 5,789 matrices.
This matches the independently counted number of triangle-free six-vertex
masks, but identifying the two encodings and proving coverage remain separate. -/
private abbrev Loc6RootOrbitFiber (r : Loc6RootId) :=
  {A : Loc6AdjMatrix // A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)}

private abbrev Loc6RootOrbitSigma :=
  Σ r : Loc6RootId, Loc6RootOrbitFiber r

private abbrev Loc6RootOrbitUnion :=
  {A : Loc6AdjMatrix // ∃ r : Loc6RootId,
    A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)}

private abbrev Loc6RootOrbitPairs :=
  {x : Loc6RootId × Loc6AdjMatrix //
    x.2 ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj x.1)}

private noncomputable instance loc6RootOrbitFiberFintype (r : Loc6RootId) :
    Fintype (Loc6RootOrbitFiber r) := loc6RootOrbitFintype r

private noncomputable instance loc6RootOrbitUnionFintype :
    Fintype Loc6RootOrbitUnion := by
  let s : Set Loc6AdjMatrix := {A | ∃ r : Loc6RootId,
    A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r)}
  have hs : s.Finite := Set.finite_univ.subset
    (by intro A hA; exact Set.mem_univ A)
  exact hs.fintype

private noncomputable instance loc6RootOrbitPairsFintype :
    Fintype Loc6RootOrbitPairs := by
  let s : Set (Loc6RootId × Loc6AdjMatrix) := {x |
    x.2 ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj x.1)}
  have hs : s.Finite := Set.finite_univ.subset
    (by intro x hx; exact Set.mem_univ x)
  exact hs.fintype

private def loc6RootOrbitSigmaPairEquiv :
    Loc6RootOrbitSigma ≃ Loc6RootOrbitPairs where
  toFun x := ⟨(x.1, x.2.val), x.2.property⟩
  invFun x := ⟨x.val.1, ⟨x.val.2, x.property⟩⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private theorem loc6_root_mem_orbit_unique (A : Loc6AdjMatrix)
    (r s : Loc6RootId)
    (hr : A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj r))
    (hs : A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj s)) :
    r = s := by
  by_contra hne
  exact (Set.disjoint_left.mp
    (loc6_root_matrix_orbits_pairwise_disjoint r s hne) hr hs).elim

private noncomputable def loc6RootOrbitPairsUnionEquiv :
    Loc6RootOrbitPairs ≃ Loc6RootOrbitUnion where
  toFun x := ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
  invFun y := ⟨(Classical.choose y.property, y.val),
    Classical.choose_spec y.property⟩
  left_inv x := by
    rcases x with ⟨⟨r, A⟩, hA⟩
    let hx : ∃ s : Loc6RootId,
        A ∈ MulAction.orbit (Equiv.Perm Loc6Vertex) (loc6RootAdj s) := ⟨r, hA⟩
    have hr : Classical.choose hx = r :=
      loc6_root_mem_orbit_unique A _ _ (Classical.choose_spec hx) hA
    apply Subtype.ext
    apply Prod.ext
    · exact hr
    · rfl
  right_inv y := by
    apply Subtype.ext
    rfl

theorem loc6_root_matrix_orbit_union_card :
    @Fintype.card Loc6RootOrbitUnion loc6RootOrbitUnionFintype = 5789 := by
  calc
    _ = @Fintype.card Loc6RootOrbitPairs loc6RootOrbitPairsFintype :=
      Fintype.card_congr loc6RootOrbitPairsUnionEquiv.symm
    _ = Fintype.card Loc6RootOrbitSigma :=
      Fintype.card_congr loc6RootOrbitSigmaPairEquiv.symm
    _ = ∑ r : Loc6RootId,
        @Fintype.card (Loc6RootOrbitFiber r) (loc6RootOrbitFiberFintype r) :=
      Fintype.card_sigma
    _ = ∑ r : Loc6RootId, loc6RootMatrixOrbitCard r := by
      apply Finset.sum_congr rfl
      intro r hr
      rfl
    _ = 5789 := loc6_root_matrix_orbit_card_sum

end Erdos23
