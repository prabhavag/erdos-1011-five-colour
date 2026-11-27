import Erdos1011R5KernelLean4Web

/-!
# Residual edge bounds for orders 74 and 75

A non-bipartite triangle-free graph has strictly fewer edges than the corresponding
Turán graph. If eleven vertices contain a pentagon, the pentagon and its complement
span at most six and nine edges, respectively, and at most twelve edges cross the cut.
-/

namespace Erdos1011
open SimpleGraph

theorem strict_mantel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hn : ¬ G.Colorable 2) :
    G.edgeFinset.card < (turanGraph (Fintype.card V) 2).edgeFinset.card := by
  by_contra! h
  have hext : G.IsTuranMaximal 2 := by
    refine ⟨htri, fun H _ ht => ?_⟩
    exact (show H.edgeFinset.card ≤ (turanGraph (Fintype.card V) 2).edgeFinset.card by
      rw [card_edgeFinset_turanGraph]
      exact ht.card_edgeFinset_le).trans h
  obtain ⟨e⟩ := hext.nonempty_iso_turanGraph
  apply hn
  apply Colorable.of_hom e.toHom
  exact ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, by omega⟩) (fun hi heq ↦ hi (congrArg Fin.val heq))⟩

theorem edges_le_27_of_pentagon {H : SimpleGraph (Fin 11)} [DecidableRel H.Adj]
    (htri : H.CliqueFree 3) (cycle : cycleGraph 11 5 ≤ H) : H.edgeFinset.card ≤ 27 := by
  classical
  let C : Finset (Fin 11) := Finset.univ.filter (fun x => x.val < 5)
  let B := Cᶜ
  have cardC : C.card = 5 := by decide
  have cardB : B.card = 6 := by decide
  have d : Disjoint C B := disjoint_compl_right
  have part : C ∪ B = Finset.univ := Finset.union_compl _
  have turan (S : Finset (Fin 11)) :
      (H.induce (S : Set (Fin 11))).edgeFinset.card ≤ (turanGraph S.card 2).edgeFinset.card := by
    have tri : (H.induce (S : Set (Fin 11))).CliqueFree 3 :=
      htri.comap (Embedding.induce (G := H) (S : Set (Fin 11))).isContained
    rw [card_edgeFinset_turanGraph]
    simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using tri.card_edgeFinset_le
  have boundC := turan C
  have boundB := turan B
  rw [cardC] at boundC
  rw [cardB] at boundB
  have eC : (turanGraph 5 2).edgeFinset.card = 6 := by decide
  have eB : (turanGraph 6 2).edgeFinset.card = 9 := by decide
  rw [eC] at boundC
  rw [eB] at boundB
  have cross : adjPairCount H B C ≤ 12 := by
    have per (x : Fin 11) : (∑ y ∈ C, if H.Adj x y then 1 else 0) ≤ 2 := by
      let I := H.neighborFinset x
      have ind : (cycleGraph 11 5).IsIndepSet (I : Set (Fin 11)) := by
        intro a ha b hb hne hab
        exact (H.isIndepSet_neighborSet_of_triangleFree htri x)
          (H.mem_neighborFinset _ _ |>.mp ha) (H.mem_neighborFinset _ _ |>.mp hb) hne (cycle hab)
      have alpha := kernel_c5_local_alpha (kernelC5Slice I) (kernel_c5_slice_independent I ind)
      have hf : C.filter (H.Adj x) = I.filter (fun y => y.val < 5) := by
        ext y
        simp [C, I, and_comm]
      rw [← Finset.card_filter, hf, ← kernel_c5_slice_map, Finset.card_map]
      exact alpha
    exact (Finset.sum_le_sum (s := B) (fun x _ => per x)).trans (by simp [cardB])
  have total := vertexDegree_sum_eq_twice_edgeCount H
  rw [sum_vertexDegree_eq_adjPairCount_univ H, edgeCount_eq_edgeFinset_card_r4 H] at total
  rw [← part, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) C,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) B,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H C B,
    adjPairCount_self_eq_twice_induce_edgeFinset_card,
    adjPairCount_self_eq_twice_induce_edgeFinset_card] at total
  omega

run_cmd R5Kernel.checkStandardAxioms ``edges_le_27_of_pentagon

end Erdos1011
