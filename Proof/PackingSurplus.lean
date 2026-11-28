module

public import R5Kernel.Parts.M021
public import Packing

/-! Applying tight-support packing bounds to the support surplus in Kenta Kitamura's
extremal-edge reduction for Erdős problem 1011 (commit `c1a089d`). -/

@[expose] public section

namespace Erdos1011.Packing

/-- Total excess in the inequalities requiring each right support to meet at least
as many selected supports as its cardinality. -/
def slack {s : ℕ} (P B : Finset (Finset (Fin s))) : ℕ :=
  ∑ J ∈ B, (supportHits P J - J.card)

theorem hitCount_eq_supportHits {s : ℕ} (P : Finset (Finset (Fin s))) (J : Finset (Fin s)) :
    hitCount P (fun I J ↦ decide (¬Disjoint I J)) J = supportHits P J := by
  classical
  unfold hitCount supportHits
  calc
    _ = ∑ I ∈ P, if decide (¬Disjoint I J) then 1 else 0 := by
      rw [← Finset.sum_filter]
      simp
    _ = _ := Finset.sum_congr rfl fun I _ ↦ by by_cases h : Disjoint I J <;> simp [h]

/-- A single non-tight right support contributes at least one unit of slack. -/
theorem slack_pos_of_nontight {s : ℕ} {P B : Finset (Finset (Fin s))}
    (hdom : ∀ J ∈ B, J.card ≤ supportHits P J) {J : Finset (Fin s)} (hJ : J ∈ B)
    (hn : J ∉ supportTightMembers P B) : 0 < slack P B := by
  have hne : supportHits P J ≠ J.card := fun he ↦ hn (Finset.mem_filter.mpr ⟨hJ, he⟩)
  have hj := hdom J hJ
  have hterm : supportHits P J - J.card ≤ slack P B :=
    Finset.single_le_sum (f := fun K ↦ supportHits P K - K.card) (fun _ _ ↦ Nat.zero_le _) hJ
  omega

/-- If the residual colouring forces a rainbow right support and no tight support is
rainbow, the packing bound may use one extra unit of allowance. -/
theorem slack_pos_of_rainbow {s : ℕ} {P B : Finset (Finset (Fin s))}
    (hdom : ∀ J ∈ B, J.card ≤ supportHits P J) (rainbow : Finset (Fin s) → Prop)
    (hexists : ∃ J ∈ B, rainbow J) (hmiss : ∀ J ∈ supportTightMembers P B, ¬rainbow J) :
    0 < slack P B := by
  obtain ⟨J, hJB, hr⟩ := hexists
  exact slack_pos_of_nontight hdom hJB (fun hj ↦ hmiss J hj hr)

/-- Every selected support of a minimal representative belongs to the available
universe filtered by intersection with the tight union. -/
theorem subset_items_meeting_tight_union {s : ℕ} {P B U : Finset (Finset (Fin s))}
    (hsub : P ⊆ U) (hmin : ∀ I ∈ P, ∃ J ∈ B,
      supportHits P J = J.card ∧ ¬Disjoint I J) :
    P ⊆ U.filter (fun I ↦ ¬Disjoint I (supportTightUnion P B)) := by
  intro I hI
  obtain ⟨J, hJB, hJ, hmeet⟩ := hmin I hI
  obtain ⟨v, hvI, hvJ⟩ := Finset.not_disjoint_iff.mp hmeet
  exact Finset.mem_filter.mpr ⟨hsub hI, Finset.not_disjoint_iff.mpr
    ⟨v, hvI, mem_supportTightUnion_iff.mpr ⟨J, hJB, hJ, hvJ⟩⟩⟩

/-- Every uncovered vertex in the tight union yields the singleton capacity used by
the pricing check. A candidate bound only has to hold on tight supports containing it. -/
theorem singleton_capacity {s k : ℕ} {P B : Finset (Finset (Fin s))} {v : Fin s}
    (hcover : ∃ J ∈ supportTightMembers P B, v ∈ J)
    (hcap : ∀ J ∈ supportTightMembers P B, v ∈ J → J.card ≤ k) :
    hitCount P (fun I j ↦ decide (j ∈ I)) v ≤ k := by
  obtain ⟨J, hJ, hvJ⟩ := hcover
  have ht : supportHits P J = J.card := (Finset.mem_filter.mp hJ).2
  have h := (supportHits_ge_incidence_of_mem (P := P) hvJ).trans_eq ht |>.trans (hcap J hJ hvJ)
  simpa [hitCount, ← Finset.sum_filter] using h

/-- Deleting unneeded supports can only increase surplus. The surviving surplus
is exactly the selected weight minus the total slack, with natural subtraction. -/
theorem supportSurplus_le_weight_sub_slack {s : ℕ} {A P B : Finset (Finset (Fin s))}
    (hcompat : DegreeCompatible A B) (hP : P ⊆ A)
    (hdom : ∀ J ∈ B, J.card ≤ supportHits P J) :
    supportSurplus A B ≤ supportWeight P - slack P B := by
  apply (supportSurplus_le_supportSurplus_subset hP
    (fun I hI ↦ hcompat.1 I (Finset.mem_sdiff.mp hI).1)).trans
  have cross : supportCross P B = supportWeight B + slack P B := by
    unfold supportCross supportWeight slack
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    have h := hdom J hJ
    omega
  unfold supportSurplus
  rw [cross]
  omega

/-- A verified tight-cover tree for every minimal representative bounds the support
surplus of the original graph families. The leaf allowance includes the actual slack,
so a non-tight support can justify a one-unit relaxation of its packing bound. -/
theorem supportSurplus_le_of_cover_trees {s q : ℕ} {A B candidates : Finset (Finset (Fin s))}
    (hcompat : DegreeCompatible A B) (hBcand : B ⊆ candidates)
    (trees : ∀ P ⊆ A, (∀ J ∈ B, J.card ≤ supportHits P J) →
      (∀ I ∈ P, ∃ J ∈ B, supportHits P J = J.card ∧ ¬Disjoint I J) →
      CoverTree candidates (fun chosen uncovered k ↦
        chosen ⊆ supportTightMembers P B →
        (∀ v ∈ uncovered, ∃ J ∈ supportTightMembers P B, v ∈ J) →
        (∀ J ∈ supportTightMembers P B, J.card ≤ k) → supportWeight P ≤ q + slack P B)
        ∅ (supportTightUnion P B) s) :
    supportSurplus A B ≤ q := by
  obtain ⟨P, hP, hdom, hmin⟩ := exists_support_minimal_representative hcompat.2
  have tree := trees P hP hdom hmin
  have hweight : supportWeight P ≤ q + slack P B := by
    apply tree.sound (tight := supportTightMembers P B)
      (fun _ hJ ↦ hBcand (Finset.mem_filter.mp hJ).1)
      (fun _ _ _ valid ↦ valid) (Finset.empty_subset _)
    · intro v hv
      obtain ⟨J, hJB, hJ, hvJ⟩ := mem_supportTightUnion_iff.mp hv
      exact ⟨J, Finset.mem_filter.mpr ⟨hJB, hJ⟩, hvJ⟩
    · intro J _
      exact (Finset.card_le_univ J).trans_eq (Fintype.card_fin s)
  have h := supportSurplus_le_weight_sub_slack hcompat hP hdom
  omega

end Erdos1011.Packing
