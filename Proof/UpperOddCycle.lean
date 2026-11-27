import Upper74

/-!
# Residual edge budgets on 49 through 73 vertices

A pentagon accounts for five edges and sees at most two edges from each outside vertex.
Mantel bounds the induced complement. For longer odd cycles we use strict Mantel on the
whole residual. At $n=51$ the allowance is the proposed edge bound minus
$\lfloor(n-s)^2/4\rfloor$. The worst charge is the maximum of the residual edge budget
plus the proposed support certificate over the possible odd cycle lengths.

| Residual size | Target surplus for cycles of lengths 5, 7, 9, 11 | Worst charge | Allowance at 51 |
| --- | --- | --- | --- |
| 8 | 34, 31 | 47 | 49 |
| 9 | 48, 44, 40 | 65 | 70 |
| 10 | 64, 60, 56 | 85 | 91 |
| 11 | 82, 77, 73, 68 | 108 | 111 |

The finite table proof checks every order through 73. The surplus targets are hypotheses.
-/

namespace Erdos1011
open SimpleGraph

/-- The number of edges in a triangle-free graph on $s\le 11$ vertices with a labelled
pentagon is at most $5+2(s-5)+\lfloor(s-5)^2/4\rfloor$. -/
theorem edges_of_pentagon {s : ℕ} (hs : 5 ≤ s) (ht : s ≤ 11)
    {H : SimpleGraph (Fin s)} [DecidableRel H.Adj] (tri : H.CliqueFree 3)
    (cycle : cycleGraph s 5 ≤ H) :
    H.edgeFinset.card ≤ 5 + 2 * (s - 5) + (s - 5) ^ 2 / 4 := by
  classical
  let inc : Fin 5 ↪ Fin s := Fin.castLEEmb hs
  let C := Finset.univ.map inc
  let B := Cᶜ
  have cardC : C.card = 5 := by simp [C]
  have cardB : B.card = s - 5 := by simp [B, Finset.card_compl, cardC]
  have d : Disjoint C B := disjoint_compl_right
  have part : C ∪ B = Finset.univ := Finset.union_compl _
  have lift {a b : Fin 5} (h : (cycleGraph 5 5).Adj a b) : H.Adj (inc a) (inc b) := by
    apply cycle
    change inc a ≠ inc b ∧ (cycleRel s 5 (inc a) (inc b) ∨ cycleRel s 5 (inc b) (inc a))
    exact ⟨fun eq => h.ne (inc.injective eq), h.2⟩
  have localCount (x : Fin s) : (∑ y ∈ C, if H.Adj x y then 1 else 0) ≤ 2 := by
    let J := Finset.univ.filter (fun a : Fin 5 => H.Adj x (inc a))
    have independent : (cycleGraph 5 5).IsIndepSet (J : Set (Fin 5)) := by
      intro a ha b hb hne hab
      exact (H.isIndepSet_neighborSet_of_triangleFree tri x)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 (inc.injective.ne hne) (lift hab)
    simpa only [C, Finset.sum_map, J, Finset.card_filter] using kernel_c5_local_alpha J independent
  have incident (S : Finset (Fin s)) : adjPairCount H S C ≤ S.card * 2 :=
    (Finset.sum_le_sum (s := S) (fun x _ => localCount x)).trans (by simp)
  have inside := incident C
  have crossing := incident B
  rw [cardB] at crossing
  rw [cardC] at inside
  have triB : (H.induce (B : Set (Fin s))).CliqueFree 3 :=
    tri.comap (Embedding.induce (G := H) (B : Set (Fin s))).isContained
  have hb := triB.card_edgeFinset_le
  dsimp only at hb
  rw [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, cardB] at hb
  have floor (k : ℕ) (hk : k ≤ 6) : (k ^ 2 - (k % 2) ^ 2) * (2 - 1) / (2 * 2) +
      (k % 2).choose 2 = k ^ 2 / 4 := by interval_cases k <;> decide
  rw [floor _ (by omega)] at hb
  have total := vertexDegree_sum_eq_twice_edgeCount H
  rw [sum_vertexDegree_eq_adjPairCount_univ H, edgeCount_eq_edgeFinset_card_r4 H,
    ← part, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) C,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) B,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H C B,
    adjPairCount_self_eq_twice_induce_edgeFinset_card (G := H) B] at total
  omega

/-- Surplus targets for the cycle and isolate support certificates. -/
def cycleTarget : ℕ → ℕ → ℕ
  | 8, 5 => 34 | 8, 7 => 31
  | 9, 5 => 48 | 9, 7 => 44 | 9, 9 => 40
  | 10, 5 => 64 | 10, 7 => 60 | 10, 9 => 56
  | 11, 5 => 82 | 11, 7 => 77 | 11, 9 => 73 | 11, 11 => 68
  | _, _ => 0

/-- The finite packing inequalities to prove for the twelve cycle models. -/
def CycleTargets : Prop :=
  ∀ {s ℓ : ℕ}, 8 ≤ s → s ≤ 11 → 5 ≤ ℓ → ℓ ≤ s → Odd ℓ →
    ∀ {A B : Finset (Finset (Fin s))}, A ⊆ cycleTypes s ℓ → B ⊆ cycleTypes s ℓ →
      DegreeCompatible A B → supportSurplus A B ≤ cycleTarget s ℓ

/-- The residual edge allowance for a labelled odd cycle. -/
def cycleEdgesBudget (s ℓ : ℕ) :=
  if ℓ = 5 then 5 + 2 * (s - 5) + (s - 5) ^ 2 / 4 else kernelMantelBudget s - 1

/-- Bound the residual edges using its labelled cycle. -/
theorem cycle_edge_bound {n s ℓ : ℕ} (hs : 5 ≤ s) (ht : s ≤ 11)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u v : Fin n}
    (high : HighChromaticTriangleFree 5 n G) (adj : G.Adj u v)
    (scard : (residualSet G u v).ncard = s) (f : Fin s ↪ Fin n)
    (onto : Set.range f = residualSet G u v)
    (edges : ∀ {x y}, (cycleGraph s ℓ).Adj x y → G.Adj (f x) (f y)) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤ cycleEdgesBudget s ℓ := by
  classical
  by_cases h : ℓ = 5
  · subst ℓ
    have bounded := edges_of_pentagon hs ht
      (high.1.comap (Embedding.comap f G).isContained) (by intro x y h; exact edges h)
    have iso : G.comap f ≃g G.induce (Set.range f) := (Embedding.comap f G).isoInduceRange
    have eq : Set.range f = (residualFinset G u v : Set (Fin n)) :=
      onto.trans (Set.ext fun _ => mem_residualFinset_iff.symm)
    rw [eq] at iso
    change _ ≤ 5 + 2 * (s - 5) + (s - 5) ^ 2 / 4
    simpa only [← iso.card_edgeFinset_eq] using bounded
  · have bound := strict_residual_edge_bound high adj scard
    simp only [cycleEdgesBudget, if_neg h]
    omega

/-- The edge and surplus targets fit at each admissible order and residual size.
The second alternative is the degree-sum exclusion at order 49, residual size 11. -/
private theorem budget_table : ∀ i : Fin 25, ∀ j : Fin 4, ∀ k : Fin 4,
    let n := 49 + i.val
    let s := 8 + j.val
    let ℓ := 5 + 2 * k.val
    ℓ ≤ s →
    (n - s) ^ 2 / 4 + cycleEdgesBudget s ℓ + cycleTarget s ℓ ≤ (n - 6) ^ 2 / 4 + 5 ∨
      n * (n - s) < 4 * ((n - 6) ^ 2 / 4 + 6) := by decide +kernel

/-- For orders 49 through 73, the numerical surplus bounds in `cycleTarget` suffice
for all residuals of size 8 through 11. The universally quantified certificate hypothesis
ranges over the two compatible families of independent sets for each cycle model. -/
theorem upper_of_cycle_targets {n : ℕ} (hn : 49 ≤ n) (hn' : n ≤ 73)
    (cert : CycleTargets)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  generalize scard : (residualSet G u v).ncard = s at hs ht
  obtain ⟨ℓ, minℓ, maxℓ, odd, f, onto, edges⟩ := kernel_high_five_spanning_odd_cycle hG.1 huv scard
  have compat := degreeCompatible_of_degree_sum_max hG huv hD hA hB
  have surplus := kernel_supportSurplus_le_of_cycle_embedding hG.1.1 f onto edges compat
    (cert hs ht minℓ maxℓ odd)
  have he := cycle_edge_bound (by omega) ht hG.1 huv scard f onto edges
  have bound := upper_of_residual_terms hG huv hA hB he surplus
  rw [scard] at bound
  obtain ⟨a, ha⟩ := odd
  have table := budget_table ⟨n - 49, by omega⟩ ⟨s - 8, by omega⟩ ⟨a - 2, by omega⟩
  dsimp only at table
  rw [show 49 + (n - 49) = n by omega, show 8 + (s - 8) = s by omega,
    show 5 + 2 * (a - 2) = ℓ by omega] at table
  rcases table maxℓ with good | impossible
  · exact bound.trans good
  · have partition := degreeSumPair_add_residual_ncard_eq_n hG.1.1 huv
    have average := four_mul_edgeCount_le_of_high_extremal_edge hG hD
    rw [show degreeSumPair (G, (u, v)) = n - s by omega] at average
    omega

/-- A seven-vertex residual certificate with edge count plus support surplus at most 27,
together with the larger cycle certificates, gives the upper bound from 50 through 73. -/
theorem upper_of_seven_and_cycle_targets {n : ℕ} (hn : 50 ≤ n) (hn' : n ≤ 73)
    (cert : CycleTargets)
    (seven : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (u v : Fin n),
      HighExtremal 5 n H → H.Adj u v →
      (∀ K a b, HighExtremalEdgePairs 5 n (K, (a, b)) →
        degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v))) →
      DistinctSupportsOn H u v (edgeSideASet H u v) →
      DistinctSupportsOn H u v (edgeSideBSet H u v) →
      (residualSet H u v).ncard = 7 →
      (H.induce (residualFinset H u v : Set (Fin n))).edgeFinset.card +
        supportSurplus (supportFamilyA H u v) (supportFamilyB H u v) ≤ 27)
    {G : SimpleGraph (Fin n)} (hG : HighChromaticTriangleFree 5 n G) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  by_contra! h
  obtain ⟨H, u, v, hH, huv, hD, hA, hB, hs, ht, large⟩ :=
    exists_residual_seven_to_eleven_of_counterexample hG h
  by_cases h7 : (residualSet H u v).ncard = 7
  · have sevenBound := seven H u v hH huv hD hA hB h7
    have bound := upper_of_residual_terms hH huv hA hB (le_refl _) (le_refl _)
    rw [h7] at bound
    have arith : (n - 7) ^ 2 / 4 + 27 ≤ (n - 6) ^ 2 / 4 + 5 := by
      interval_cases n <;> decide
    omega
  · exact large.not_ge (upper_of_cycle_targets (by omega) hn' cert hH huv hD hA hB (by omega) ht)

run_cmd R5Kernel.checkStandardAxioms ``upper_of_seven_and_cycle_targets

private def nearBudget (n s ℓ : ℕ) : ℕ :=
  match s, ℓ with
  | 8, 5 => 57 | 8, _ => 46
  | 9, _ => 82
  | 10, 5 => if n = 72 then 112 else 113 | 10, _ => 107
  | 11, 5 => if n = 72 then 138 else 140 | 11, _ => 129
  | _, _ => 0

/-- A surplus bound uniform over compatible families supported on the indicated cycle. -/
def CycleSurplusBound (s ℓ q : ℕ) : Prop :=
  ∀ {A B : Finset (Finset (Fin s))}, A ⊆ cycleTypes s ℓ → B ⊆ cycleTypes s ℓ →
    DegreeCompatible A B → supportSurplus A B ≤ q

private theorem upper_of_model_table {n : ℕ} (q : ℕ → ℕ → ℕ)
    (model : ∀ s ℓ, 8 ≤ s → s ≤ 11 → 5 ≤ ℓ → ℓ ≤ s → Odd ℓ → CycleSurplusBound s ℓ (q s ℓ))
    (budget : ∀ s ℓ, 8 ≤ s → s ≤ 11 → 5 ≤ ℓ → ℓ ≤ s → Odd ℓ →
      (n - s) ^ 2 / 4 + cycleEdgesBudget s ℓ + q s ℓ ≤ (n - 6) ^ 2 / 4 + 5)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  generalize scard : (residualSet G u v).ncard = s at hs ht
  obtain ⟨ℓ, minℓ, maxℓ, odd, f, onto, edges⟩ := kernel_high_five_spanning_odd_cycle hG.1 huv scard
  have compat := degreeCompatible_of_degree_sum_max hG huv hD hA hB
  have surplus := kernel_supportSurplus_le_of_cycle_embedding hG.1.1 f onto edges compat
    (model s ℓ hs ht minℓ maxℓ odd)
  have he := cycle_edge_bound (by omega) ht hG.1 huv scard f onto edges
  have bound := upper_of_residual_terms hG huv hA hB he surplus
  rw [scard] at bound
  exact bound.trans (budget s ℓ hs ht minℓ maxℓ odd)

/-- At 73 vertices the larger residuals need a single improved pentagon bound,
on eleven vertices. At 72 vertices the ten-vertex pentagon also needs one unit of
improvement. All other rows follow from Kitamura's certificates. -/
theorem upper_72_73_of_pentagon_bounds {n : ℕ} (hn : 72 ≤ n) (hn' : n ≤ 73)
    (ten : n = 72 → CycleSurplusBound 10 5 112)
    (eleven : CycleSurplusBound 11 5 (if n = 72 then 138 else 140))
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  have model (s ℓ : ℕ) (lo : 8 ≤ s) (hi : s ≤ 11) (hl : 5 ≤ ℓ) (ht : ℓ ≤ s) (ho : Odd ℓ) :
      CycleSurplusBound s ℓ (nearBudget n s ℓ) := by
    intro A B ha hb hab
    obtain ⟨k, hk⟩ := ho
    interval_cases s
    · obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
      · exact kernel_s8c5_supportSurplus_le_57 ha hb hab
      · exact kernel_s8c7_supportSurplus_le_46 ha hb hab
    · exact cycle_surplus_bound (by decide : 8 ≤ 9) (by decide) hl ht ⟨k, hk⟩ ha hb hab
    · obtain rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by omega
      · by_cases eq : n = 72
        · simpa only [nearBudget, if_pos eq] using ten eq ha hb hab
        · simpa only [nearBudget, if_neg eq] using S10C5.supportSurplus_le_113 ha hb hab
      · exact S10C7.supportSurplus_le_107 ha hb hab
      · exact (S10C9.supportSurplus_le_92 ha hb hab).trans (by simp [nearBudget])
    · obtain rfl | rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 := by omega
      · exact eleven ha hb hab
      · exact kernel_s11c7_supportSurplus_le_129 ha hb hab
      · exact (kernel_s11c9_supportSurplus_le_116 ha hb hab).trans (by simp [nearBudget])
      · exact (kernel_c11_supportSurplus_le_103 ha hb hab).trans (by simp [nearBudget])
  refine upper_of_model_table (nearBudget n) model ?_ hG huv hD hA hB hs ht
  intro s ℓ hs ht minℓ maxℓ odd
  have table : ∀ i : Fin 2, ∀ j k : Fin 4,
      let n := 72 + i.val
      let s := 8 + j.val
      let ℓ := 5 + 2 * k.val
      ℓ ≤ s → (n - s) ^ 2 / 4 + cycleEdgesBudget s ℓ + nearBudget n s ℓ ≤
        (n - 6) ^ 2 / 4 + 5 := by decide
  obtain ⟨k, hk⟩ := odd
  have row := table ⟨n - 72, by omega⟩ ⟨s - 8, by omega⟩ ⟨k - 2, by omega⟩
  dsimp only at row
  rw [show 72 + (n - 72) = n by omega, show 8 + (s - 8) = s by omega,
    show 5 + 2 * (k - 2) = ℓ by omega] at row
  exact row maxℓ

run_cmd R5Kernel.checkStandardAxioms ``upper_72_73_of_pentagon_bounds

private def seventyBudget : ℕ → ℕ → ℕ
  | 8, 5 => 34 | 8, _ => 46
  | 9, 5 => 82 | 9, _ => 73
  | 10, _ => 82
  | 11, 5 => 82 | 11, _ => 129
  | _, _ => 0

/-- From 70 to 73 vertices, the pentagon bounds 34 and 82 at sizes 8 and 11, and
the transported bound 82 at size 10, suffice for all residuals larger than seven. -/
theorem upper_70_73_of_budgets {n : ℕ} (hn : 70 ≤ n) (hn' : n ≤ 73)
    (eight : CycleSurplusBound 8 5 34)
    (ten : ∀ ℓ, 5 ≤ ℓ → ℓ ≤ 10 → Odd ℓ → CycleSurplusBound 10 ℓ 82)
    (eleven : CycleSurplusBound 11 5 82)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  refine upper_of_model_table seventyBudget ?_ ?_ hG huv hD hA hB hs ht
  · intro s ℓ lo hi hl hlt hodd A B ha hb hab
    obtain ⟨k, hk⟩ := hodd
    interval_cases s
    · obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
      · exact eight ha hb hab
      · exact kernel_s8c7_supportSurplus_le_46 ha hb hab
    · obtain rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by omega
      · exact kernel_s9c5_supportSurplus_le_82 ha hb hab
      · exact kernel_s9c7_supportSurplus_le_73 ha hb hab
      · exact (kernel_s9c9_supportSurplus_le_60 ha hb hab).trans (by decide)
    · exact ten ℓ hl hlt ⟨k, hk⟩ ha hb hab
    · obtain rfl | rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 := by omega
      · exact eleven ha hb hab
      · exact kernel_s11c7_supportSurplus_le_129 ha hb hab
      · exact (kernel_s11c9_supportSurplus_le_116 ha hb hab).trans (by decide)
      · exact (kernel_c11_supportSurplus_le_103 ha hb hab).trans (by decide)
  · intro s ℓ lo hi hl hlt hodd
    have table : ∀ i j k : Fin 4,
        let n := 70 + i.val
        let s := 8 + j.val
        let ℓ := 5 + 2 * k.val
        ℓ ≤ s → (n - s) ^ 2 / 4 + cycleEdgesBudget s ℓ + seventyBudget s ℓ ≤
          (n - 6) ^ 2 / 4 + 5 := by decide
    obtain ⟨k, hk⟩ := hodd
    have row := table ⟨n - 70, by omega⟩ ⟨s - 8, by omega⟩ ⟨k - 2, by omega⟩
    dsimp only at row
    rw [show 70 + (n - 70) = n by omega, show 8 + (s - 8) = s by omega,
      show 5 + 2 * (k - 2) = ℓ by omega] at row
    exact row hlt

run_cmd R5Kernel.checkStandardAxioms ``upper_70_73_of_budgets

end Erdos1011
