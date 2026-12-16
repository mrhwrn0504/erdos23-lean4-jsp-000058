module

public import Mathlib.Data.Nat.Basic

public section

namespace Erdos23

universe u

/-- A finite-length walk in an arbitrary edge relation. -/
inductive LPQSparseWalk {V : Type u} (Adj : V → V → Prop) :
    V → ℕ → V → Prop where
  | nil (u : V) : LPQSparseWalk Adj u 0 u
  | cons {u v w : V} {k : ℕ} :
      Adj u v → LPQSparseWalk Adj v k w → LPQSparseWalk Adj u (k + 1) w

/-- Append one edge to the end of a walk. -/
theorem lpqSparseWalk_snoc {V : Type u} (Adj : V → V → Prop)
    {u v w : V} {k : ℕ}
    (hwalk : LPQSparseWalk Adj u k v) (hedge : Adj v w) :
    LPQSparseWalk Adj u (k + 1) w := by
  induction hwalk with
  | nil x => exact LPQSparseWalk.cons hedge (LPQSparseWalk.nil w)
  | cons hfirst htail ih => exact LPQSparseWalk.cons hfirst (ih hedge)

/-- If labels change by at most one across every edge, a label is a lower
bound on the length of every walk from a zero-labelled source. -/
theorem lpqSparseWalk_label_le_length {V : Type u} (Adj : V → V → Prop)
    (source : V) (label : V → ℕ)
    (hsource : label source = 0)
    (hstep : ∀ {u v}, Adj u v → label v ≤ label u + 1)
    {k : ℕ} {v : V} (hwalk : LPQSparseWalk Adj source k v) :
    label v ≤ k := by
  have hgeneral : ∀ {u v : V} {m : ℕ},
      LPQSparseWalk Adj u m v → label v ≤ label u + m := by
    intro u v m hw
    induction hw with
    | nil x => simp
    | @cons x y z n hxy hyz ih =>
        calc
          label z ≤ label y + n := ih
          _ ≤ (label x + 1) + n := Nat.add_le_add_right (hstep hxy) n
          _ = label x + (n + 1) := by
            rw [Nat.add_assoc, Nat.add_comm 1 n]
  have h := hgeneral hwalk
  simpa [hsource] using h

/-- Distance labels are exact when each non-source vertex has an adjacent
parent whose label is one smaller. The edge Lipschitz condition rules out any
shorter path, while recursively following parents constructs a path of the
claimed length. -/
theorem lpqSparseWalk_exists_at_label {V : Type u} (Adj : V → V → Prop)
    (source : V) (label : V → ℕ) (parent : V → V)
    (hsource : label source = 0)
    (hparent : ∀ v, v ≠ source →
      Adj (parent v) v ∧ label (parent v) + 1 = label v) :
    ∀ v, LPQSparseWalk Adj source (label v) v := by
  have aux : ∀ k v, label v = k → LPQSparseWalk Adj source k v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro v hv
        by_cases hvs : v = source
        · subst v
          have hk : k = 0 := by simpa [hsource] using hv.symm
          subst k
          simpa [hsource] using
            (LPQSparseWalk.nil source : LPQSparseWalk Adj source 0 source)
        · obtain ⟨hedge, hdecrease⟩ := hparent v hvs
          have hlt : label (parent v) < k := by
            calc
              label (parent v) < label (parent v) + 1 := Nat.lt_succ_self _
              _ = k := hdecrease.trans hv
          have hprev := ih (label (parent v)) hlt (parent v) rfl
          have hlen : label (parent v) + 1 = k := hdecrease.trans hv
          rw [← hlen]
          exact lpqSparseWalk_snoc Adj hprev hedge
  intro v
  exact aux (label v) v rfl

/-- A parent certificate together with edge Lipschitz labels characterizes
shortest-walk distance from the source. -/
theorem lpqSparseWalk_parent_labels_are_shortest {V : Type u}
    (Adj : V → V → Prop) (source : V) (label : V → ℕ) (parent : V → V)
    (hsource : label source = 0)
    (hstep : ∀ {u v}, Adj u v → label v ≤ label u + 1)
    (hparent : ∀ v, v ≠ source →
      Adj (parent v) v ∧ label (parent v) + 1 = label v) :
    (∀ {k v}, LPQSparseWalk Adj source k v → label v ≤ k) ∧
    (∀ v, LPQSparseWalk Adj source (label v) v) := by
  constructor
  · intro k v hwalk
    exact lpqSparseWalk_label_le_length Adj source label hsource hstep hwalk
  · exact lpqSparseWalk_exists_at_label Adj source label parent hsource hparent

end Erdos23
