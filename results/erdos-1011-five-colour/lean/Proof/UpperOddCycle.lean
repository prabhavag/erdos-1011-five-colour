module

public import R5Kernel.SmallCycleEndpoint
public import R5Kernel.Probes.S11C5Local
public import R5Kernel.Parts.M013

/-! # Edge and support bounds on residual graphs containing an odd cycle

Counting edges incident with a pentagon sharpens the triangle-free edge bound.
For a longer odd cycle the residual is nonbipartite, so strict Mantel applies.
-/

@[expose] public section

namespace Erdos1011
open SimpleGraph

theorem strict_mantel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hn : ¬ G.Colorable 2) :
    G.edgeFinset.card < (turanGraph (Fintype.card V) 2).edgeFinset.card := by
  by_contra! h
  have hext : G.IsTuranMaximal 2 := by
    refine ⟨htri, fun H _ ht => ?_⟩
    exact ht.card_edgeFinset_le.trans h
  obtain ⟨e⟩ := hext.nonempty_iso_turanGraph
  apply hn
  apply Colorable.of_hom e.toHom
  exact ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, by omega⟩) (fun hi heq ↦ hi (congrArg Fin.val heq))⟩

/-- The residual of an edge in a high-five graph falls strictly below the Mantel bound. -/
theorem strict_residual_edge_bound {n s : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {u v : Fin n} (hG : HighChromaticTriangleFree 5 n G)
    (huv : G.Adj u v) (hs : (residualSet G u v).ncard = s) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card < kernelMantelBudget s := by
  classical
  let S := residualFinset G u v
  have hS : (S : Set (Fin n)) = residualSet G u v := Set.ext fun _ => mem_residualFinset_iff
  have hc : S.card = s := (residualFinset_card_eq_ncard _ _ _).trans hs
  have ht : (G.induce (S : Set (Fin n))).CliqueFree 3 :=
    hG.1.comap (Embedding.induce (G := G) (S : Set (Fin n))).isContained
  have hn : ¬ (G.induce (S : Set (Fin n))).Colorable 2 := by
    rw [hS]
    exact residual_not_colorable_two_of_high_five hG huv
  have h := strict_mantel _ ht hn
  change _ < turanNumber (Fintype.card _) 2 at h
  simpa [S, Fintype.card_coe, hc, kernelMantelBudget, turanNumber_eq] using h

/-- The number of edges in a triangle-free graph on $s\le 11$ vertices with a labelled
pentagon is at most $5+2(s-5)+\lfloor(s-5)^2/4\rfloor$. -/
theorem edges_of_pentagon {s : ℕ} (hs : 5 ≤ s) (_ht : s ≤ 11)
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
  rw [turanNumber_two, Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, cardB] at hb
  have total := vertexDegree_sum_eq_twice_edgeCount H
  rw [sum_vertexDegree_eq_adjPairCount_univ H, edgeCount_eq_edgeFinset_card_r4 H,
    ← part, adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) C,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H (C ∪ B) B,
    adjPairCount_right_union H _ _ _ d, adjPairCount_symm H C B,
    adjPairCount_self_eq_twice_induce_edgeFinset_card (G := H) B] at total
  omega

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
    simp only [cycleEdgesBudget, ite_eq_right h]
    omega

/-- The edge and surplus targets fit at each admissible order and residual size.
The second alternative is the degree-sum exclusion at order 49, residual size 11. -/

def CycleSurplusBound (s ℓ q : ℕ) : Prop :=
  ∀ {A B : Finset (Finset (Fin s))}, A ⊆ cycleTypes s ℓ → B ⊆ cycleTypes s ℓ →
    DegreeCompatible A B → supportSurplus A B ≤ q

end Erdos1011
