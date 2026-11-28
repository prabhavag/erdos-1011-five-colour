module

public import PullSupports
public import UpperReduction

/-! # Transporting a bound for independent supports to a labelled residual -/

@[expose] public section

namespace Erdos1011.Extension
open SimpleGraph

/-- Bound the edge count by a calculation on the actual labelled residual.
The allowed supports can use the independent sets of this graph. -/
theorem upper_of_labelled_residual {n s q : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : HighExtremal 5 n H) (huv : H.Adj u v)
    (hD : ∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = s) (f : Fin s ↪ Fin n) (hr : Set.range f = residualSet H u v)
    [DecidableRel H.Adj]
    (bound : ∀ A B : Finset (Finset (Fin s)),
      (∀ I ∈ A, I.Nonempty ∧ (H.comap f).IsIndepSet (I : Set (Fin s))) →
      (∀ I ∈ B, I.Nonempty ∧ (H.comap f).IsIndepSet (I : Set (Fin s))) →
      DegreeCompatible A B → (H.comap f).edgeFinset.card + supportSurplus A B ≤ q) :
    edgeCount H ≤ (n - s)^2 / 4 + q := by
  classical
  have compat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨indA, indB, hc, heq⟩ := pulled_support_data H hH.1.1 f hr compat
  have h := bound _ _ indA indB hc
  rw [← heq] at h
  have e : H.comap f ≃g H.induce (Set.range f) := (Embedding.comap f H).isoInduceRange
  have hr' : Set.range f = (residualFinset H u v : Set (Fin n)) :=
    hr.trans (Set.ext fun _ => mem_residualFinset_iff.symm)
  rw [hr'] at e
  have he := SimpleGraph.Iso.card_edgeFinset_eq (G := H.comap f)
    (G' := H.induce (residualFinset H u v : Set (Fin n))) e
  rw [he] at h
  have ambient := upper_of_residual_terms hH huv hA hB (le_refl _) (le_refl _)
  rw [hs] at ambient
  omega

end Erdos1011.Extension
