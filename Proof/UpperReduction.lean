import Erdos1011R5KernelLean4Web

/-!
# Upper-bound reduction for Erdős problem 1011

For five colours, a counterexample to the proposed upper bound must have an extremal
representative with a residual set of size between seven and eleven. The residual of an
edge consists of the vertices adjacent to neither endpoint.

This uses the extremal-edge, six-vertex classification and support-surplus results in
Kenta Kitamura's formalization at commit
[`c1a089d`](https://github.com/KitaKen1/erdos-1011-lean/tree/c1a089df40579aa3cb1dc3f22c588834691d7176/lean-r5).
In that checkout's `lean-r5` directory, build `R5Kernel.Parts.M033` with Lake and run
`lake env lean /absolute/path/to/UpperReduction.lean`.
-/

namespace Erdos1011

open SimpleGraph

/-- Two different vertices in the given side have different nonempty residual neighbourhoods. -/
def DistinctSupportsOn {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n)
    (side : Set (Fin n)) : Prop :=
  ∀ x y, x ∈ side → y ∈ side → x ≠ y → (residualType G u v x).Nonempty →
    residualType G u v x ≠ residualType G u v y

/-- Every three-colouring of the residual has a vertex on the second side whose
residual neighbours use all three colours. -/
theorem exists_rainbow_support {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v)
    (c : (G.induce (residualSet G u v)).Coloring (Fin 3)) :
    ∃ y ∈ edgeSideBSet G u v, ∀ d : Fin 3, ∃ z : residualSet G u v,
      (z : Fin n) ∈ residualType G u v y ∧ c z = d := by
  by_contra! h
  have hfour := colorable_four_of_residual_missing_color hG.1 huv c h
  have hbad : (5 : ℕ∞) ≤ 4 := hG.2.trans hfour.chromaticNumber_le
  norm_num at hbad

/-- The product term in the edge decomposition is at most the balanced product of the
two side sizes. The remaining terms are the residual edges and the support surplus. -/
theorem upper_of_residual_terms {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v)) {e q : ℕ}
    (he : (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤ e)
    (hq : supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ q) :
    edgeCount G ≤ (n - (residualSet G u v).ncard) ^ 2 / 4 + e + q := by
  have hmax := edge_maximal_of_edgeCount_max hG.1 hG.2
  have bound := edgeCount_le_full_product_plus_residual_bound_of_additive
    hmax huv hA hB he hq
  let a := (sideAFinset G u v).card.succ
  let b := (sideBFinset G u v).card.succ
  have sides : a + b + (residualSet G u v).ncard = n :=
    full_side_degree_residual_card_sum hmax.1 huv
  have product := nat_mul_le_add_sq_div_four a b
  rw [show a + b = n - (residualSet G u v).ncard by omega] at product
  exact bound.trans (Nat.add_le_add_right (Nat.add_le_add_right product _) _)

/-- If the residual has size six, the endpoint-degree product plus five bounds the
edge count. Balancing the two endpoint degrees gives the stated bound at every order. -/
theorem upper_of_six_residual {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : (residualSet G u v).ncard = 6) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  let H := G.induce (residualSet G u v)
  let label : residualSet G u v ≃ Fin 6 :=
    Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard _).trans hs)
  let iso := verified_r5_s6_isolated_iso_of_high_five hG.1 huv (Iso.map label H)
  have hmax := edge_maximal_of_edgeCount_max hG.1 hG.2
  have edges := verified_r5_s6_edge_count_le_five_of_iso iso
  have surplus := r5_s6_support_surplus_nonpositive_of_residual_embedding hmax.1
    (residualSixEmbeddingOfC5Iso iso) (residualSixEmbeddingOfC5Iso_range iso)
    (residualSixEmbeddingOfC5Iso_graph iso)
    (r5_s6_c5_isolated_high_five_forces_TFamily_A hG.1 huv iso)
    (r5_s6_c5_isolated_high_five_forces_TFamily_B hG.1 huv iso)
    (verified_r5_s6_c5_isolated_vd_count_ge_five hG.1 hmax huv iso)
  simpa [hs] using upper_of_residual_terms hG huv hA hB edges surplus

/-- Every violation of the proposed five-colour edge bound yields an extremal graph and
an edge with distinct nonempty supports on each side and a residual of size seven to eleven. -/
theorem exists_residual_seven_to_eleven_of_counterexample {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : HighChromaticTriangleFree 5 n G)
    (hbad : (n - 6) ^ 2 / 4 + 5 < edgeCount G) :
    ∃ (H : SimpleGraph (Fin n)) (u v : Fin n),
      HighExtremal 5 n H ∧ H.Adj u v ∧
      (∀ K a b, HighExtremalEdgePairs 5 n (K, (a, b)) →
        degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v))) ∧
      DistinctSupportsOn H u v (edgeSideASet H u v) ∧
      DistinctSupportsOn H u v (edgeSideBSet H u v) ∧
      7 ≤ (residualSet H u v).ncard ∧ (residualSet H u v).ncard ≤ 11 ∧
      (n - 6) ^ 2 / 4 + 5 < edgeCount H := by
  classical
  obtain ⟨H, u, v, hH, huv, hD, _, hA, hB, _⟩ :=
    exists_twinized_extremal_edge_five ⟨G, hG⟩
  have large := hbad.trans_le (hH.2 G hG)
  have six := high_five_residual_ncard_ge_six hH.1 huv
  have seven : 7 ≤ (residualSet H u v).ncard := by
    by_contra! h
    exact large.not_ge (upper_of_six_residual hH huv hA hB (by omega))
  refine ⟨H, u, v, hH, huv, hD, hA, hB, seven, ?_, large⟩
  have partition := degreeSumPair_add_residual_ncard_eq_n hH.1.1 huv
  have average := four_mul_edgeCount_le_of_high_extremal_edge hH hD
  by_contra! h
  have n12 : 12 ≤ n := by omega
  have product := Nat.mul_le_mul_left n
    (show degreeSumPair (H, (u, v)) ≤ n - 12 by omega)
  have identity : (n - 6) ^ 2 = n * (n - 12) + 36 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le n12
    rw [show 12 + k - 6 = 6 + k by omega, show 12 + k - 12 = k by omega]
    ring
  omega

/-- An additive certificate for the remaining residual sizes implies the global upper
bound. Charging intersecting pairs on the right preserves negative support surpluses. -/
theorem upper_of_residual_certificates {n : ℕ}
    (certificate : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u v : Fin n),
      HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, HighExtremalEdgePairs 5 n (K, (a, b)) →
        degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v))) →
      DistinctSupportsOn H u v (edgeSideASet H u v) →
      DistinctSupportsOn H u v (edgeSideBSet H u v) →
      7 ≤ (residualSet H u v).ncard → (residualSet H u v).ncard ≤ 11 →
      (n - (residualSet H u v).ncard) ^ 2 / 4 +
          (H.induce (residualFinset H u v : Set (Fin n))).edgeFinset.card +
          supportWeight (supportFamilyA H u v) + supportWeight (supportFamilyB H u v) ≤
        (n - 6) ^ 2 / 4 + 5 + supportCross (supportFamilyA H u v) (supportFamilyB H u v))
    {G : SimpleGraph (Fin n)} (hG : HighChromaticTriangleFree 5 n G) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  by_contra! h
  obtain ⟨H, u, v, hH, huv, hD, hA, hB, h7, h11, large⟩ :=
    exists_residual_seven_to_eleven_of_counterexample hG h
  have budget := certificate H u v hH huv hD hA hB h7 h11
  have identity := edgeCount_add_supportCross_eq_full_product_plus_residual
    (edge_maximal_of_edgeCount_max hH.1 hH.2) huv hA hB
  let a := (sideAFinset H u v).card.succ
  let b := (sideBFinset H u v).card.succ
  have sides : a + b + (residualSet H u v).ncard = n :=
    full_side_degree_residual_card_sum hH.1.1 huv
  have product := nat_mul_le_add_sq_div_four a b
  rw [show a + b = n - (residualSet H u v).ncard by omega] at product
  dsimp only [a, b] at product
  omega

run_cmd R5Kernel.checkStandardAxioms ``upper_of_residual_certificates

end Erdos1011
