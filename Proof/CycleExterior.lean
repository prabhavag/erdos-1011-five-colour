module

meta import R5Kernel.Audit
public import R5Kernel.Parts.M013
public import CycleIndependent

/-!
# A residual odd cycle and the vertices outside it

An exterior edge forces each independent support to omit one exterior vertex.
If the exterior is edgeless, all edges meet the cycle, and each vertex sees at
most half the cycle. This applies to any labelled cycle, including a cycle with chords.
-/

@[expose] public section

namespace Erdos1011.Extension
open SimpleGraph

/-- A triangle-free graph containing a labelled cycle either has a stronger
independence bound or has relatively few edges. -/
theorem cycle_exterior_dichotomy {s ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓs : ℓ ≤ s)
    (H : SimpleGraph (Fin s)) [DecidableRel H.Adj] (tri : H.CliqueFree 3)
    (cycle : cycleGraph s ℓ ≤ H) :
    (∀ J : Finset (Fin s), H.IsIndepSet (J : Set (Fin s)) →
      J.card ≤ s - (ℓ + 1) / 2 - 1) ∨
    H.edgeFinset.card ≤ ℓ * (ℓ / 2) / 2 + (s - ℓ) * (ℓ / 2) := by
  classical
  let inc := Fin.castLEEmb hℓs
  let C := Finset.univ.map inc
  let B := Cᶜ
  have cardC : C.card = ℓ := by simp [C]
  have cardB : B.card = s - ℓ := by simp [B, Finset.card_compl, cardC]
  have lift {a b : Fin ℓ} (h : (cycleGraph ℓ ℓ).Adj a b) : H.Adj (inc a) (inc b) := by
    apply cycle
    change inc a ≠ inc b ∧ (cycleRel s ℓ (inc a) (inc b) ∨ cycleRel s ℓ (inc b) (inc a))
    exact ⟨fun eq => h.ne (inc.injective eq), h.2⟩
  have slice (J : Finset (Fin s)) (ind : H.IsIndepSet (J : Set (Fin s))) :
      (J ∩ C).card ≤ ℓ / 2 := by
    let K := Finset.univ.filter (fun a : Fin ℓ => inc a ∈ J)
    have small : (cycleGraph ℓ ℓ).IsIndepSet (K : Set (Fin ℓ)) := by
      intro a ha b hb ne edge
      exact ind (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (inc.injective.ne ne) (lift edge)
    have half := cycle_independent hℓ (le_refl _) small
    have hmap : K.map inc = J ∩ C := by
      ext x
      simp only [K, C, Finset.mem_map, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨ha, a, rfl⟩
      · rintro ⟨ha, a, rfl⟩
        exact ⟨a, ha, rfl⟩
    rw [← hmap, Finset.card_map]
    omega
  by_cases extEdge : ∃ a ∈ B, ∃ b ∈ B, H.Adj a b
  · left
    intro J ind
    obtain ⟨a, ha, b, hb, edge⟩ := extEdge
    have subset : J \ C ⊆ B := fun _ hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    have strict : J \ C ⊂ B := by
      apply (Finset.ssubset_iff_of_subset subset).mpr
      by_cases aJ : a ∈ J
      · refine ⟨b, hb, fun hx => ?_⟩
        exact ind aJ (Finset.mem_sdiff.mp hx).1 edge.ne edge
      · exact ⟨a, ha, fun hx => aJ (Finset.mem_sdiff.mp hx).1⟩
    have outside := Finset.card_lt_card strict
    rw [cardB] at outside
    have inside := slice J ind
    have split := Finset.card_sdiff_add_card_inter J C
    omega
  · right
    have per (x : Fin s) : (∑ y ∈ C, if H.Adj x y then 1 else 0) ≤ ℓ / 2 := by
      have h := slice (H.neighborFinset x) (by
        simpa only [coe_neighborFinset] using H.isIndepSet_neighborSet_of_triangleFree tri x)
      have eq : C.filter (H.Adj x) = H.neighborFinset x ∩ C := by
        ext y
        simp [and_comm]
      rwa [← Finset.card_filter, eq]
    have incident (S : Finset (Fin s)) : adjPairCount H S C ≤ S.card * (ℓ / 2) :=
      (Finset.sum_le_sum (s := S) (fun x _ => per x)).trans (by simp)
    have inside := incident C
    have crossing := incident B
    rw [cardC] at inside
    rw [cardB] at crossing
    have extZero : adjPairCount H B B = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      exact ite_eq_right (fun e => extEdge ⟨a, ha, b, hb, e⟩)
    have d : Disjoint C B := disjoint_compl_right
    have part : C ∪ B = Finset.univ := Finset.union_compl _
    have total := vertexDegree_sum_eq_twice_edgeCount H
    rw [sum_vertexDegree_eq_adjPairCount_univ H, edgeCount_eq_edgeFinset_card_r4 H,
      ← part, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) C,
      adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) B,
      adjPairCount_right_union H _ _ _ d, adjPairCount_symm H C B, extZero] at total
    omega

run_cmd R5Kernel.checkStandardAxioms ``cycle_exterior_dichotomy

end Erdos1011.Extension
