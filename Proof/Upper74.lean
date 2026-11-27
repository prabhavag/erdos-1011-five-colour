import UpperLarge
import UpperPentagon

/-!
# Residuals of size eight to eleven at orders 74 and 75

Strict Mantel suffices up to ten vertices. For eleven vertices distinguish pentagons,
which leave at most 27 residual edges, from longer cycles, which allow less surplus.
-/

namespace Erdos1011
open SimpleGraph

/-- The residual of an edge in a high-five graph falls strictly below the Mantel bound. -/
theorem strict_residual_edge_bound {n s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u v : Fin n} (hG : HighChromaticTriangleFree 5 n G)
    (huv : G.Adj u v) (hs : (residualSet G u v).ncard = s) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card < kernelMantelBudget s := by
  classical
  let S := residualFinset G u v
  have hS : (S : Set (Fin n)) = residualSet G u v := Set.ext fun _ => mem_residualFinset_iff
  have hc : S.card = s := (residualFinset_card_eq_ncard _ _ _).trans hs
  have ht : (G.induce (S : Set (Fin n))).CliqueFree 3 :=
    hG.1.comap (Embedding.induce (G := G) (S : Set (Fin n))).isContained
  have hn : ¬ (G.induce (S : Set (Fin n))).Colorable 2 := by
    rw [hS]
    exact residual_not_colorable_two_of_high_five hG huv
  have h := strict_mantel _ ht hn
  rw [card_edgeFinset_turanGraph, Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, hc] at h
  simpa [kernelMantelBudget] using h

private theorem residual_pentagon_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u v : Fin n} (tri : G.CliqueFree 3)
    (f : Fin 11 ↪ Fin n) (onto : Set.range f = residualSet G u v)
    (edges : ∀ {x y}, (cycleGraph 11 5).Adj x y → G.Adj (f x) (f y)) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤ 27 := by
  classical
  have htri : (G.comap f).CliqueFree 3 := tri.comap (Embedding.comap f G).isContained
  have bound := edges_le_27_of_pentagon htri (by intro x y h; exact edges h)
  have iso : G.comap f ≃g G.induce (Set.range f) := (Embedding.comap f G).isoInduceRange
  have eq : Set.range f = (residualFinset G u v : Set (Fin n)) :=
    onto.trans (Set.ext fun _ => mem_residualFinset_iff.symm)
  rw [eq] at iso
  simpa only [← iso.card_edgeFinset_eq] using bound

/-- At orders 74 and 75 the upper bound holds for extremal residuals of sizes eight
through eleven. -/
theorem upper_of_residual_eight_to_eleven_74 {n : ℕ} (hn : 74 ≤ n) (hn' : n ≤ 75)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  generalize hcard : (residualSet G u v).ncard = s at hs ht
  obtain ⟨ℓ, hℓ, hℓs, odd, f, onto, edges⟩ := kernel_high_five_spanning_odd_cycle hG.1 huv hcard
  have comp := degreeCompatible_of_degree_sum_max hG huv hD hA hB
  have he := strict_residual_edge_bound hG.1 huv hcard
  have hq := kernel_supportSurplus_le_of_cycle_embedding hG.1.1 f onto edges comp
    (cycle_surplus_bound hs ht hℓ hℓs odd)
  by_cases h11 : s = 11
  · rcases h11 with rfl
    by_cases h5 : ℓ = 5
    · subst ℓ
      have bound := upper_of_residual_terms hG huv hA hB (residual_pentagon_bound hG.1.1 f onto edges) hq
      rw [hcard] at bound
      exact bound.trans (by interval_cases n <;> decide)
    · have cycleBound : ∀ {A B : Finset (Finset (Fin 11))},
          A ⊆ cycleTypes 11 ℓ → B ⊆ cycleTypes 11 ℓ → DegreeCompatible A B → supportSurplus A B ≤ 129 := by
        intro A B h₁ h₂ hd
        obtain ⟨k, hk⟩ := odd
        obtain rfl | rfl | rfl : ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 := by omega
        · exact kernel_s11c7_supportSurplus_le_129 h₁ h₂ hd
        · exact (kernel_s11c9_supportSurplus_le_116 h₁ h₂ hd).trans (by decide)
        · exact (kernel_c11_supportSurplus_le_103 h₁ h₂ hd).trans (by decide)
      have hq' := kernel_supportSurplus_le_of_cycle_embedding hG.1.1 f onto edges comp cycleBound
      have bound := upper_of_residual_terms hG huv hA hB he.le hq'
      rw [hcard] at bound
      exact bound.trans (by interval_cases n <;> decide)
  · have hle : (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤
        kernelMantelBudget s - 1 := by omega
    have bound := upper_of_residual_terms hG huv hA hB hle hq
    rw [hcard] at bound
    have hs10 : s ≤ 10 := by omega
    exact bound.trans (by interval_cases s <;> interval_cases n <;> decide)

run_cmd R5Kernel.checkStandardAxioms ``upper_of_residual_eight_to_eleven_74

end Erdos1011
