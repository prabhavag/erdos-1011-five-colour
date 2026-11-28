module

meta import R5Kernel.Audit
public import BinomialRows
public import UniformPacking

/-! # A binomial upper bound for the surplus of two families of supports

A support is determined by three subsets, one of the complement of the tight
union, one of the tight union outside its largest tight member, and one of
that member. Grouping these subsets by cardinality gives the binomial price
certificate without enumerating labelled graphs or support families.
-/

@[expose] public section

namespace Erdos1011.Packing.Uniform
open Finset

private theorem byCard {V : Type*} (S : Finset V) (g : ℕ → ℕ) :
    ∑ X ∈ S.powerset, g X.card =
      ∑ t ∈ range (S.card + 1), S.card.choose t * g t := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using (Finset.sum_powerset_apply_card g (x := S))

private theorem byThreeCards {V : Type*} (O D J : Finset V) (g : ℕ → ℕ → ℕ → ℕ) :
    ∑ X ∈ O.powerset ×ˢ (D.powerset ×ˢ J.powerset), g X.1.card X.2.1.card X.2.2.card =
      ∑ o ∈ range (O.card + 1), O.card.choose o *
        ∑ d ∈ range (D.card + 1), D.card.choose d *
          ∑ k ∈ range (J.card + 1), J.card.choose k * g o d k := by
  simp only [sum_product]
  rw [← byCard O (fun o => ∑ d ∈ range (D.card + 1), D.card.choose d *
    ∑ k ∈ range (J.card + 1), J.card.choose k * g o d k)]
  apply sum_congr rfl
  intro X _
  rw [← byCard D (fun d => ∑ k ∈ range (J.card + 1), J.card.choose k * g X.card d k)]
  apply sum_congr rfl
  intro Y _
  exact byCard J _

/-- For a given tight union and tight support, the binomial row bounds
the price of all allowed supports. -/
theorem value_le_binomialRow {s α : ℕ} (U : Finset (Finset (Fin s)))
    (R J : Finset (Fin s)) (hJR : J ⊆ R) (a b : ℕ) (size : ∀ I ∈ U, I.card ≤ α) :
    value U R J a b ≤ binomialRow s α R.card J.card a b := by
  classical
  let O := Rᶜ
  let D := R \ J
  let parts (I : Finset (Fin s)) := (I ∩ O, I ∩ D, I ∩ J)
  have join (I : Finset (Fin s)) : ((I ∩ O) ∪ (I ∩ D)) ∪ (I ∩ J) = I := by
    ext x
    simp only [O, D, mem_union, mem_inter, mem_sdiff, mem_compl]
    tauto
  have inj : Function.Injective parts := by
    intro I K h
    have eq := congrArg (fun p : Finset (Fin s) × Finset (Fin s) × Finset (Fin s) =>
      (p.1 ∪ p.2.1) ∪ p.2.2) h
    simpa only [parts, join] using eq
  have hsize (I : Finset (Fin s)) :
      I.card = (I ∩ O).card + (I ∩ D).card + (I ∩ J).card := by
    have h1 : Disjoint (I ∩ O) (I ∩ D) := by
      apply disjoint_left.mpr
      intro x hx hy
      exact (mem_compl.mp (mem_inter.mp hx).2) (mem_sdiff.mp (mem_inter.mp hy).2).1
    have h2 : Disjoint ((I ∩ O) ∪ (I ∩ D)) (I ∩ J) := by
      apply disjoint_left.mpr
      intro x hx hy
      have hj := (mem_inter.mp hy).2
      rcases mem_union.mp hx with hx | hx
      · exact (mem_compl.mp (mem_inter.mp hx).2) (hJR hj)
      · exact (mem_sdiff.mp (mem_inter.mp hx).2).2 hj
    rw [← card_union_of_disjoint h1, ← card_union_of_disjoint h2, join]
  let F (p : Finset (Fin s) × Finset (Fin s) × Finset (Fin s)) :=
    patternExcess α a b p.1.card p.2.1.card p.2.2.card
  have single (I : Finset (Fin s)) (hI : I ∈ U) : excess R J I a b = F (parts I) := by
    have sz := hsize I
    have good := size I hI
    have hj : (I ∩ J).card = 0 ↔ Disjoint I J := by
      rw [card_eq_zero, disjoint_iff_inter_eq_empty]
    change excess R J I a b = patternExcess α a b (I ∩ O).card (I ∩ D).card (I ∩ J).card
    unfold excess patternExcess
    by_cases h : Disjoint I R
    · have h1 : Disjoint I D := h.mono_right sdiff_subset
      have h2 : Disjoint I J := h.mono_right hJR
      have d0 : (I ∩ D).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp h1, card_empty]
      simp only [h, ite_true, d0, hj.mpr h2, zero_add, true_or]
    · obtain ⟨x, hix, hrx⟩ := not_disjoint_iff.mp h
      have pos : 0 < (I ∩ D).card + (I ∩ J).card := by
        by_cases hx : x ∈ J
        · have : 0 < (I ∩ J).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hix, hx⟩⟩
          omega
        · have : 0 < (I ∩ D).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨hix, mem_sdiff.mpr ⟨hrx,hx⟩⟩⟩
          omega
      have admissible : ¬ ((I ∩ D).card + (I ∩ J).card = 0 ∨
          α < (I ∩ O).card + (I ∩ D).card + (I ∩ J).card) := by omega
      rw [ite_eq_right h, ite_eq_right admissible, ← sz]
      by_cases hit : Disjoint I J
      · simp only [ite_eq_left hit, ite_eq_left (hj.mpr hit), D]
      · simp only [ite_eq_right hit, ite_eq_right (fun hz => hit (hj.mp hz)), D]
  have selected : U.image parts ⊆ O.powerset ×ˢ (D.powerset ×ˢ J.powerset) := by
    intro p hp
    obtain ⟨I, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩⟩
  have weak := sum_le_sum_of_subset (f := F) selected
  rw [sum_image (fun _ _ _ _ h => inj h)] at weak
  have total := byThreeCards O D J (patternExcess α a b)
  change (∑ p ∈ O.powerset ×ˢ (D.powerset ×ˢ J.powerset), F p) = _ at total
  rw [total] at weak
  simp only [O, D, card_compl, Fintype.card_fin, card_sdiff_of_subset hJR] at weak
  unfold value binomialRow
  rw [card_sdiff_of_subset hJR, sum_congr rfl single]
  exact Nat.add_le_add_left weak _

/-- Every price certificate for the binomial rows proves the corresponding
support-surplus bound. -/
theorem supportSurplus_le_of_binomial_rows {s α q : ℕ} {A B U : Finset (Finset (Fin s))}
    (hA : A ⊆ U) (hB : B ⊆ U) (hcomp : DegreeCompatible A B) (size : ∀ I ∈ U, I.card ≤ α)
    (rows : ∀ r j, r ≤ s → j ≤ r → j ≤ α → ∃ a b, binomialRow s α r j a b < 2 * (q + 1)) :
    supportSurplus A B ≤ q := by
  apply supportSurplus_le_of_values hA hB hcomp
  intro R J hJ hJR
  obtain ⟨a,b,h⟩ := rows R.card J.card (by simpa using card_le_univ R) (card_le_card hJR) (size J hJ)
  exact ⟨a,b,(value_le_binomialRow U R J hJR a b size).trans_lt h⟩

run_cmd R5Kernel.checkStandardAxioms ``supportSurplus_le_of_binomial_rows

end Erdos1011.Packing.Uniform
