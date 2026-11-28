module

public import RainbowPull
public import SevenModels

/-! # Reducing the seven-vertex case to eight support-family inequalities -/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph

/-- A certificate may use that each side contains a rainbow support for every
three-colouring of the residual model. -/
def SevenCertificate (q : ℕ) : Prop :=
  ∀ (t : Fin 8) (A B : Finset (Finset (Fin 7))),
    (∀ I ∈ A, I.Nonempty ∧ (SevenModels.core t).IsIndepSet (I : Set (Fin 7))) →
    (∀ I ∈ B, I.Nonempty ∧ (SevenModels.core t).IsIndepSet (I : Set (Fin 7))) →
    DegreeCompatible A B →
    (∀ c : (SevenModels.core t).Coloring (Fin 3), ∃ I ∈ A, ∀ d, ∃ i ∈ I, c i = d) →
    (∀ c : (SevenModels.core t).Coloring (Fin 3), ∃ I ∈ B, ∀ d, ∃ i ∈ I, c i = d) →
    (SevenModels.core t).edgeFinset.card + supportSurplus A B ≤ q

/-- Transfer the numerical certificates to the edge count of the actual graph. -/
theorem seven_of_certificate {n q : ℕ} (certificate : SevenCertificate q)
    {H : SimpleGraph (Fin n)} {u v : Fin n} (hH : HighExtremal 5 n H) (huv : H.Adj u v)
    (hD : ∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = 7) : edgeCount H ≤ (n - 7)^2 / 4 + q := by
  classical
  obtain ⟨t, f, hr, hadj⟩ := SevenModels.exists_core hH.1 huv hs
  have compat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨indA, indB, hc, heq⟩ := pulled_support_data H hH.1.1 f hr compat
  have hmodel : SevenModels.core t = H.comap f := by
    apply SimpleGraph.ext
    funext i j
    exact propext (hadj i j)
  have ha := rich_pull_A hH.1 huv f hr (SevenModels.core t) hadj
  have hb := rich_pull_B hH.1 huv f hr (SevenModels.core t) hadj
  have bound := certificate t _ _ (by simpa only [hmodel] using indA)
    (by simpa only [hmodel] using indB) hc ha hb
  rw [← heq] at bound
  have e : H.comap f ≃g H.induce (Set.range f) := (Embedding.comap f H).isoInduceRange
  have hr' : Set.range f = (residualFinset H u v : Set (Fin n)) := by
    rw [hr]
    ext x
    exact mem_residualFinset_iff.symm
  rw [hr'] at e
  let iso : SevenModels.core t ≃g H.comap f := by
    rw [hmodel]
  have eqcard := SimpleGraph.Iso.card_edgeFinset_eq (G := SevenModels.core t)
    (G' := H.induce (residualFinset H u v : Set (Fin n))) (iso.trans e)
  rw [eqcard] at bound
  have h := upper_of_residual_terms hH huv hA hB (le_refl _) (le_refl _)
  rw [hs] at h
  omega

end Erdos1011.Extension
