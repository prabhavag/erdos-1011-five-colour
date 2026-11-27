import Erdos1011R5KernelLean4Web
import UpperLarge
import SevenDense
import Lower

/-!
# The exact five-colour threshold from 76 through 79 vertices

The size-seven pentagon bound uses explicit colourings. The other finite
support bounds used here are proved in Kenta Kitamura's Erdős 1011 project.
-/

namespace Erdos1011.Five

open SimpleGraph

private theorem upper_seven {n : ℕ} (hn : 76 ≤ n) (hn' : n ≤ 79)
    {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : HighExtremal 5 n H) (huv : H.Adj u v)
    (hD : ∀ K a b, HighExtremalEdgePairs 5 n (K, (a, b)) →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = 7) :
    edgeCount H ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  let : DecidableRel H.Adj := Classical.decRel _
  obtain ⟨ℓ, hl, hr, ho, f, hf, hAdj⟩ := kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have hcompat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  have hnum : (n - 7) ^ 2 / 4 + 40 ≤ (n - 6) ^ 2 / 4 + 5 := by
    interval_cases n <;> decide
  obtain ⟨k, hk⟩ := ho
  obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
  · have hq := kernel_supportSurplus_le_of_cycle_embedding hH.1.1
      f hf hAdj hcompat S7C5.supportSurplus_le_32
    have covered (x : Fin n) (hux : ¬ H.Adj u x) (hvx : ¬ H.Adj v x) : ∃ i, f i = x := by
      change x ∈ Set.range f
      rw [hf]
      exact ⟨fun he => hvx (by simpa only [he] using huv.symm), fun he => hux (by simpa only [he] using huv), hux, hvx⟩
    have hsmall := Extension.SevenDense.edges_le_eight H hH.1.1 hH.1.2 u v f covered
      (hAdj (by decide : (Erdos1011.cycleGraph 7 5).Adj 0 1))
      (hAdj (by decide : (Erdos1011.cycleGraph 7 5).Adj 1 2))
      (hAdj (by decide : (Erdos1011.cycleGraph 7 5).Adj 2 3))
      (hAdj (by decide : (Erdos1011.cycleGraph 7 5).Adj 3 4))
      (hAdj (by decide : (Erdos1011.cycleGraph 7 5).Adj 0 4))
    have e : H.comap f ≃g H.induce (Set.range f) := (Embedding.comap f H).isoInduceRange
    have hset : Set.range f = (residualFinset H u v : Set (Fin n)) := by
      rw [hf]
      ext x
      exact mem_residualFinset_iff.symm
    rw [hset] at e
    have he : (H.induce (residualFinset H u v : Set (Fin n))).edgeFinset.card ≤ 8 := by
      rw [← e.card_edgeFinset_eq]
      exact hsmall
    have h := upper_of_residual_terms hH huv hA hB he hq
    rw [hs] at h
    omega
  · have hq := kernel_supportSurplus_le_of_cycle_embedding hH.1.1
      f hf hAdj hcompat S7C7.supportSurplus_le_27
    have he := kernel_residual_edge_bound_of_triangle_free_card hH.1.1 hs
    have h := upper_of_residual_terms hH huv hA hB he hq
    rw [hs, show kernelMantelBudget 7 = 12 by decide] at h
    omega

/-- From 76 through 79 vertices, the least edge count forcing a triangle in
a graph of chromatic number at least five is $\lfloor(n-6)^2/4\rfloor+6$. -/
theorem exact_76_79 {n : ℕ} (hn : 76 ≤ n) (hn' : n ≤ 79) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) := by
  apply (isLeast_iff_edge_bound (n := n) (by omega)).2
  intro G htri hχ
  change edgeCount G ≤ _
  by_contra! hbad
  obtain ⟨H, u, v, hH, huv, hD, hA, hB, hlo, hhi, hlarge⟩ :=
    exists_residual_seven_to_eleven_of_counterexample (G := G) ⟨htri, hχ⟩ hbad
  by_cases hs : (residualSet H u v).ncard = 7
  · exact hlarge.not_ge (upper_seven hn hn' hH huv hD hA hB hs)
  · exact hlarge.not_ge (upper_of_residual_eight_to_eleven hn hn' hH huv hD hA hB
      (by omega) hhi)

run_cmd R5Kernel.checkStandardAxioms ``exact_76_79

/-- The four new orders together with Kitamura's theorem give the threshold
for every order at least 76. -/
theorem exact_ge76 {n : ℕ} (hn : 76 ≤ n) :
    IsLeast (Erdos1011.thresholds 5 n) ((n - 6) ^ 2 / 4 + 6) := by
  by_cases h80 : 80 ≤ n
  · apply (isLeast_iff_edge_bound (n := n) (by omega)).2
    intro G htri hχ
    have h := verified_r5_upper_ge80_of_s7_shape_auto_and_direct_odd_cycles n h80 G ⟨htri, hχ⟩
    rwa [fiveCandidate_recenter h80] at h
  · exact exact_76_79 hn (by omega)

run_cmd R5Kernel.checkStandardAxioms ``exact_ge76

end Erdos1011.Five
