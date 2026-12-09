import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Constructions.SumProd

/-- Feldman and Wilce, arXiv:2608.13320v1, Question 1, in its Hausdorff form. -/
def wishpool_target_prop : Prop :=
  ∃ (X : Type) (topology : TopologicalSpace X),
    letI : TopologicalSpace X := topology
    T2Space X ∧ CountablyCompactSpace X ∧
      ∃ R : SimpleGraph X,
        IsClosed {p : X × X | R.Adj p.1 p.2} ∧
        (∀ K : Set X, R.IsClique K → K.Finite) ∧
        ¬ (∃ N : ℕ, ∀ K : Set X, R.IsClique K → K.ncard ≤ N)
