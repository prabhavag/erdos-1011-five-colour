module

meta import R5Kernel.Audit
public import CycleExteriorTwo
public import ExteriorBudget

/-! # A ten-vertex residual graph containing a pentagon

Among the five exterior vertices, an independent set of four forces all exterior
edges to share the remaining vertex. The two exterior dichotomies give three
possible pairs of edge and independence bounds. -/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph Packing.Uniform

/-- The edge count and compatible-family surplus together are at most 82. -/
theorem ten_pentagon_surplus (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]
    (tri : H.CliqueFree 3) (cycle : cycleGraph 10 5 ≤ H) (edgeCap : H.edgeFinset.card ≤ 21)
    (A B : Finset (Finset (Fin 10)))
    (indA : ∀ I ∈ A, I.Nonempty ∧ H.IsIndepSet (I : Set (Fin 10)))
    (indB : ∀ I ∈ B, I.Nonempty ∧ H.IsIndepSet (I : Set (Fin 10)))
    (compatible : DegreeCompatible A B) :
    H.edgeFinset.card + supportSurplus A B ≤ 82 := by
  have price (k : ℕ) (hk : 5 ≤ k) (ht : k ≤ 10) (odd : Odd k)
      (cap : ∀ I : Finset (Fin 10), H.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 10 - (k + 1) / 2) :
      supportSurplus A B ≤ binomialBudget 10 k :=
    binomial_card_bound 10 k (by decide) (by decide) hk ht odd A B
      (fun I hi => ⟨(indA I hi).1, cap I (indA I hi).2⟩)
      (fun I hi => ⟨(indB I hi).1, cap I (indB I hi).2⟩) compatible
  rcases cycle_exterior_dichotomy (by decide) (by decide) H tri cycle with capSix | noExterior
  · rcases cycle_exterior_two_dichotomy (by decide) (by decide) H tri cycle with capFive | star
    · have q : supportSurplus A B ≤ 59 := price 9 (by decide) (by decide) (by decide) capFive
      omega
    · have q : supportSurplus A B ≤ 63 := price 7 (by decide) (by decide) (by decide) capSix
      change H.edgeFinset.card ≤ 19 at star
      omega
  · have q : supportSurplus A B ≤ 66 := price 5 (by decide) (by decide) (by decide) (by
      intro I ind
      apply cycle_independent (s := 10) (ℓ := 5) (by decide) (by decide)
      intro x hx y hy ne adj
      exact ind hx hy ne (cycle adj))
    change H.edgeFinset.card ≤ 15 at noExterior
    omega

run_cmd R5Kernel.checkStandardAxioms ``ten_pentagon_surplus

end Erdos1011.Extension
