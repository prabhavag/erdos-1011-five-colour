module

public import R5Kernel.SmallCycleEndpoint
public import EightModels

/-! # Encoding a triangle-free pentagon extension on eight vertices -/

@[expose] public section

namespace Erdos1011.Extension.EightModels
open SimpleGraph

def mask (a : Fin 11) : ℕ := #[0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20][a.val]?.getD 0

private def packFive (g : Fin 5 → Bool) : Fin 32 :=
  (BitVec.ofBoolListLE (List.ofFn g)).toFin

private def packThree (g : Fin 3 → Bool) : Fin 8 :=
  (BitVec.ofBoolListLE (List.ofFn g)).toFin

private theorem pack5 (g : Fin 5 → Bool) (i : Fin 5) :
    (packFive g).val.testBit i.val = g i := by
  change (BitVec.ofBoolListLE (List.ofFn g)).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

private theorem pack3 (g : Fin 3 → Bool) (i : Fin 3) :
    (packThree g).val.testBit i.val = g i := by
  change (BitVec.ofBoolListLE (List.ofFn g)).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

private def inc (i : Fin 5) : Fin 8 := i.castLE (by decide)

private theorem mask_of_vertex (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (hc : Erdos1011.cycleGraph 8 5 ≤ H) (v : Fin 8) :
    ∃ a : Fin 11, ∀ i : Fin 5, (mask a).testBit i.val = decide (H.Adj (inc i) v) := by
  let g (i : Fin 5) := decide (H.Adj (inc i) v)
  let m : Fin 32 := packFive g
  have bit (i : Fin 5) : m.val.testBit i.val = g i := pack5 _ _
  have ok (i j : Fin 5) (h : (Erdos1011.cycleGraph 8 5).Adj (inc i) (inc j)) :
      ¬(m.val.testBit i.val = true ∧ m.val.testBit j.val = true) := by
    rw [bit, bit]
    rintro ⟨hi, hj⟩
    exact ht _ (is3Clique_triple_iff.mpr ⟨hc h, of_decide_eq_true hi, of_decide_eq_true hj⟩)
  have allMasks : ∀ m : Fin 32, (∀ i j : Fin 5, (Erdos1011.cycleGraph 8 5).Adj (inc i) (inc j) →
      ¬(m.val.testBit i.val = true ∧ m.val.testBit j.val = true)) → ∃ a : Fin 11, mask a = m.val := by
    decide +kernel
  obtain ⟨a, ha⟩ := allMasks m ok
  exact ⟨a, fun i => ha ▸ bit i⟩

/-- Three independent pentagon neighbourhoods and three outside edges determine
the entire labelled residual. -/
theorem represent_pentagon (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj]
    (ht : H.CliqueFree 3) (hc : Erdos1011.cycleGraph 8 5 ≤ H) :
    ∃ (a b c : Fin 11) (f : Fin 8), H = pentagon (mask a) (mask b) (mask c) f.val := by
  obtain ⟨a, ha⟩ := mask_of_vertex H ht hc 5
  obtain ⟨b, hb⟩ := mask_of_vertex H ht hc 6
  obtain ⟨c, hd⟩ := mask_of_vertex H ht hc 7
  let g : Fin 3 → Bool := ![decide (H.Adj 5 6), decide (H.Adj 5 7), decide (H.Adj 6 7)]
  let f : Fin 8 := packThree g
  have hf (i : Fin 3) : f.val.testBit i.val = g i := pack3 _ _
  refine ⟨a, b, c, f, ?_⟩
  let P := pentagon (mask a) (mask b) (mask c) f.val
  apply SimpleGraph.ext
  funext x y
  apply propext
  have ordered (x y : Fin 8) (hxy : x < y) : H.Adj x y ↔ P.Adj x y := by
    fin_cases x <;> fin_cases y <;> try (exfalso; revert hxy; decide)
    · exact iff_of_true (hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 0 1)) (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have hn : ¬ H.Adj 0 2 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h,
        hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 0 1), hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 2 1)⟩)
      exact iff_of_false hn (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have hn : ¬ H.Adj 0 3 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h,
        hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 0 4), hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 3 4)⟩)
      exact iff_of_false hn (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · exact iff_of_true (hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 0 4)) (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have bit := ha 0
      change (mask a).testBit 0 = decide (H.Adj 0 5) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hb 0
      change (mask b).testBit 0 = decide (H.Adj 0 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hd 0
      change (mask c).testBit 0 = decide (H.Adj 0 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · exact iff_of_true (hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 1 2)) (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have hn : ¬ H.Adj 1 3 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h,
        hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 1 2), hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 3 2)⟩)
      exact iff_of_false hn (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have hn : ¬ H.Adj 1 4 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h,
        hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 1 0), hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 4 0)⟩)
      exact iff_of_false hn (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have bit := ha 1
      change (mask a).testBit 1 = decide (H.Adj 1 5) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hb 1
      change (mask b).testBit 1 = decide (H.Adj 1 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hd 1
      change (mask c).testBit 1 = decide (H.Adj 1 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · exact iff_of_true (hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 2 3)) (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have hn : ¬ H.Adj 2 4 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h,
        hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 2 3), hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 4 3)⟩)
      exact iff_of_false hn (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have bit := ha 2
      change (mask a).testBit 2 = decide (H.Adj 2 5) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hb 2
      change (mask b).testBit 2 = decide (H.Adj 2 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hd 2
      change (mask c).testBit 2 = decide (H.Adj 2 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · exact iff_of_true (hc (by decide : (Erdos1011.cycleGraph 8 5).Adj 3 4)) (by simp [P, pentagon, fromRel_adj, pentagonLink])
    · have bit := ha 3
      change (mask a).testBit 3 = decide (H.Adj 3 5) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hb 3
      change (mask b).testBit 3 = decide (H.Adj 3 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hd 3
      change (mask c).testBit 3 = decide (H.Adj 3 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := ha 4
      change (mask a).testBit 4 = decide (H.Adj 4 5) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hb 4
      change (mask b).testBit 4 = decide (H.Adj 4 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hd 4
      change (mask c).testBit 4 = decide (H.Adj 4 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hf 0
      change f.val.testBit 0 = decide (H.Adj 5 6) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hf 1
      change f.val.testBit 1 = decide (H.Adj 5 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]
    · have bit := hf 2
      change f.val.testBit 2 = decide (H.Adj 6 7) at bit
      simp [P, pentagon, fromRel_adj, pentagonLink, bit]

  rcases lt_trichotomy x y with h | rfl | h
  · exact ordered _ _ h
  · simp
  · simpa only [H.adj_comm y, P.adj_comm y] using ordered _ _ h

end Erdos1011.Extension.EightModels
