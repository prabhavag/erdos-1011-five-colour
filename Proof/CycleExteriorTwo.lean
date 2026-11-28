module

meta import R5Kernel.Audit
public import CycleIncidence

/-! # An exterior with at most one vertex outside a large independent support -/

@[expose] public section

namespace Erdos1011.Extension
open SimpleGraph

/-- A large independent set forces a star or an edgeless graph off the labelled
cycle. The exterior then has at most one fewer edge than vertices. -/
theorem cycle_exterior_two_dichotomy {s ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓs : ℓ ≤ s)
    (H : SimpleGraph (Fin s)) [DecidableRel H.Adj] (tri : H.CliqueFree 3)
    (cycle : cycleGraph s ℓ ≤ H) :
    (∀ J : Finset (Fin s), H.IsIndepSet (J : Set (Fin s)) →
      J.card ≤ s - (ℓ + 1) / 2 - 2) ∨
    H.edgeFinset.card ≤ ℓ * (ℓ / 2) / 2 + (s - ℓ) * (ℓ / 2) + (s - ℓ - 1) := by
  classical
  by_cases cap : ∀ J : Finset (Fin s), H.IsIndepSet (J : Set (Fin s)) →
      J.card ≤ s - (ℓ + 1) / 2 - 2
  · exact Or.inl cap
  right
  push Not at cap
  obtain ⟨J, ind, large⟩ := cap
  let C := cycleVertices hℓs
  let B := Cᶜ
  let K := B ∩ J
  let D := B \ J
  have cardB : B.card = s - ℓ := by simp [B, C, cycleVertices, Finset.card_compl]
  have cardD : D.card ≤ 1 := by
    have hi := cycle_intersection_card_le hℓ hℓs H cycle J ind
    have a := Finset.card_sdiff_add_card_inter B J
    have b := Finset.card_sdiff_add_card_inter J C
    rw [Finset.sdiff_eq_inter_compl J C, Finset.inter_comm J Cᶜ] at b
    change D.card + K.card = B.card at a
    change K.card + (J ∩ C).card = J.card at b
    change (J ∩ C).card ≤ ℓ / 2 at hi
    omega
  have zero (S : Finset (Fin s)) (h : ∀ x ∈ S, ∀ y ∈ S, ¬H.Adj x y) :
      adjPairCount H S S = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    exact ite_eq_right (h x hx y hy)
  have d0 := zero D (fun x hx y hy edge => edge.ne (Finset.card_le_one.mp cardD x hx y hy))
  have k0 := zero K (fun _ hx _ hy edge =>
    ind (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2 edge.ne edge)
  have cross : adjPairCount H D K ≤ D.card * K.card := by
    have row (x : Fin s) : (∑ y ∈ K, if H.Adj x y then 1 else 0) ≤ K.card := by
      rw [← Finset.card_filter]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact (Finset.sum_le_sum (s := D) (fun x _ => row x)).trans (by simp)
  have d : Disjoint D K := Finset.disjoint_sdiff_inter _ _
  have partition : D ∪ K = B := Finset.sdiff_union_inter _ _
  have sizes : D.card + K.card = B.card := (Finset.card_union_of_disjoint d).symm.trans
    (congrArg Finset.card partition)
  apply edges_from_cycle_incidence hℓ hℓs H tri cycle
  change adjPairCount H B B ≤ 2 * (s - ℓ - 1)
  rw [← partition, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (D ∪ K) D,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (D ∪ K) K,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H K D, d0, k0]
  obtain h | h : D.card = 0 ∨ D.card = 1 := by omega
  · rw [h, Nat.zero_mul] at cross
    omega
  · rw [h, Nat.one_mul] at cross
    omega

run_cmd R5Kernel.checkStandardAxioms ``cycle_exterior_two_dichotomy

end Erdos1011.Extension
