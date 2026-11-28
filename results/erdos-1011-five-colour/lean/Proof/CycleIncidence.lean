module

public import R5Kernel.Parts.M013
public import CycleIndependent

/-! # Counting edges incident with a labelled cycle -/

@[expose] public section

namespace Erdos1011.Extension
open SimpleGraph

def cycleVertices {s ℓ : ℕ} (h : ℓ ≤ s) : Finset (Fin s) := Finset.univ.map (Fin.castLEEmb h)

/-- Only half the cycle can belong to an independent set. -/
theorem cycle_intersection_card_le {s ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓs : ℓ ≤ s)
    (H : SimpleGraph (Fin s)) (cycle : cycleGraph s ℓ ≤ H)
    (J : Finset (Fin s)) (ind : H.IsIndepSet (J : Set (Fin s))) :
    (J ∩ cycleVertices hℓs).card ≤ ℓ / 2 := by
  classical
  let inc := Fin.castLEEmb hℓs
  let C := Finset.univ.map inc
  have lift {a b : Fin ℓ} (h : (cycleGraph ℓ ℓ).Adj a b) : H.Adj (inc a) (inc b) := by
    apply cycle
    change inc a ≠ inc b ∧ (cycleRel s ℓ (inc a) (inc b) ∨ cycleRel s ℓ (inc b) (inc a))
    exact ⟨fun eq => h.ne (inc.injective eq), h.2⟩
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
  change (J ∩ C).card ≤ ℓ / 2
  rw [← hmap, Finset.card_map]
  omega

/-- If the exterior has at most `k` edges, the labelled cycle accounts for at most
half its degree sum inside the cycle and its incident edges from outside. -/
theorem edges_from_cycle_incidence {s ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hℓs : ℓ ≤ s)
    (H : SimpleGraph (Fin s)) [DecidableRel H.Adj] (tri : H.CliqueFree 3)
    (cycle : cycleGraph s ℓ ≤ H)
    (outside : adjPairCount H (cycleVertices hℓs)ᶜ (cycleVertices hℓs)ᶜ ≤ 2 * k) :
    H.edgeFinset.card ≤ ℓ * (ℓ / 2) / 2 + (s - ℓ) * (ℓ / 2) + k := by
  classical
  let C := cycleVertices hℓs
  let B := Cᶜ
  have cardC : C.card = ℓ := by simp [C, cycleVertices]
  have cardB : B.card = s - ℓ := by simp [B, Finset.card_compl, cardC]
  change adjPairCount H B B ≤ 2 * k at outside
  have per (x : Fin s) : (∑ y ∈ C, if H.Adj x y then 1 else 0) ≤ ℓ / 2 := by
    have h := cycle_intersection_card_le hℓ hℓs H cycle (H.neighborFinset x) (by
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
  have d : Disjoint C B := disjoint_compl_right
  have part : C ∪ B = Finset.univ := Finset.union_compl _
  have total := vertexDegree_sum_eq_twice_edgeCount H
  rw [sum_vertexDegree_eq_adjPairCount_univ H, edgeCount_eq_edgeFinset_card_r4 H,
    ← part, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) C,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) B,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H C B] at total
  omega

end Erdos1011.Extension
