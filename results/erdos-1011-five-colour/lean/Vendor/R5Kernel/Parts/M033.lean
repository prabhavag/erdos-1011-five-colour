module

/- Adapted from Kenta Kitamura’s erdos-1011-lean for the Lean 4.37 module system. -/

public import R5Kernel.Parts.M030

@[expose] public section

/- Source module: Erdos1011Final. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxErrors 1

open Lean Elab Command

/-! Structural and edge-count bounds for a six-vertex residual.
Adapted from the six-vertex part of Kitamura’s `R5Kernel.Parts.M033`. -/

namespace Erdos1011
open SimpleGraph

theorem verified_r5_s6_attached_c5_impossible
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HighChromaticTriangleFree 5 n G) {u v : Fin n} (huv : G.Adj u v)
    {H : SimpleGraph (Fin 6)}
    (e : (G.induce (residualSet G u v)) ≃g H)
    (hatt : attachedC5In6 H) : False := by
  obtain ⟨C, hImage⟩ := induced_good_coloring_of_attached_c5 hG.1 e hatt
  have hmissing := residual_good_coloring_missing_colors hG.1 huv C hImage
  have h4 := colorable_four_of_residual_missing_color hG.1 huv C hmissing
  have hbad : (5 : ℕ∞) ≤ 4 := hG.2.trans h4.chromaticNumber_le
  norm_num at hbad

/- The finite shape certificate now applies directly to any six-point
   residual of a high-five triangle-free graph.  The attached branch is
   eliminated by the theorem above; the remaining branch is exactly the
   isolated-C₅ support interface below. -/
theorem verified_r5_s6_shape_of_high_five
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HighChromaticTriangleFree 5 n G) {u v : Fin n} (huv : G.Adj u v)
    {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (e : (G.induce (residualSet G u v)) ≃g H) :
    attachedC5In6 H ∨ graphIsoS6C5 H := by
  exact induced_six_shape_classification hG.1 e
    (residual_not_colorable_two_of_high_five hG huv)

/-- A high-five residual on the isolated pentagon requires at least five V/D supports. -/
theorem verified_r5_s6_c5_isolated_vd_count_ge_five
    {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : HighChromaticTriangleFree 5 n G)
    (hmax : IsEdgeMaximalTriangleFree G)
    {u v : Fin n} (huv : G.Adj u v)
    (e : (G.induce (residualSet G u v)) ≃g s6c5Graph) :
    5 ≤
      (∑ I ∈ pullSupportFamilyEmbedding (residualSixEmbeddingOfC5Iso e)
          (supportFamilyA G u v) \ s6TFamily,
        if I ∈ s6VDFamily then 1 else 0) +
      (∑ J ∈ pullSupportFamilyEmbedding (residualSixEmbeddingOfC5Iso e)
          (supportFamilyB G u v) \ s6TFamily,
        if J ∈ s6VDFamily then 1 else 0) := by
  by_contra hlt
  have hle :
      (∑ I ∈ pullSupportFamilyEmbedding (residualSixEmbeddingOfC5Iso e)
          (supportFamilyA G u v) \ s6TFamily,
        if I ∈ s6VDFamily then 1 else 0) +
      (∑ J ∈ pullSupportFamilyEmbedding (residualSixEmbeddingOfC5Iso e)
          (supportFamilyB G u v) \ s6TFamily,
        if J ∈ s6VDFamily then 1 else 0) ≤ 4 := by
    omega
  have h4 := r5_s6_c5_isolated_four_colorable_of_vd_count_le_four
    hG.1 hmax huv e hle
  have hbad : (5 : ℕ∞) ≤ 4 := hG.2.trans h4.chromaticNumber_le
  norm_num at hbad

theorem verified_r5_s6_isolated_iso_nonempty_of_high_five
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HighChromaticTriangleFree 5 n G)
    {u v : Fin n} (huv : G.Adj u v)
    {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (eH : (G.induce (residualSet G u v)) ≃g H) :
    Nonempty ((G.induce (residualSet G u v)) ≃g s6c5Graph) := by
  rcases verified_r5_s6_shape_of_high_five hG huv eH with hatt | hiso
  · exact (verified_r5_s6_attached_c5_impossible hG huv eH hatt).elim
  · exact ⟨eH.trans (graphIsoS6C5Iso hiso).symm⟩

noncomputable def verified_r5_s6_isolated_iso_of_high_five
    {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : HighChromaticTriangleFree 5 n G)
    {u v : Fin n} (huv : G.Adj u v)
    {H : SimpleGraph (Fin 6)} [DecidableRel H.Adj]
    (eH : (G.induce (residualSet G u v)) ≃g H) :
    (G.induce (residualSet G u v)) ≃g s6c5Graph :=
  Classical.choice (verified_r5_s6_isolated_iso_nonempty_of_high_five hG huv eH)

/- The isolated model has exactly five residual edges.  Transporting its
   labelled embedding through the finite residual set gives the edge bound
   required by the decomposition identity, so this hypothesis need not be
   supplied separately once the model is known. -/
theorem verified_r5_s6_edge_count_le_five_of_iso
    {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n}
    (e : (G.induce (residualSet G u v)) ≃g s6c5Graph) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤ 5 := by
  let f := residualSixEmbeddingOfC5Iso e
  let T := residualFinset G u v
  have hrange : Set.range f = (T : Set (Fin n)) := by
    rw [residualSixEmbeddingOfC5Iso_range e]
    ext z
    exact (mem_residualFinset_iff (G := G) (u := u) (v := v)).symm
  let g : Fin 6 → (T : Set (Fin n)) := fun i =>
    ⟨f i, by
      have hi : f i ∈ (T : Set (Fin n)) := by
        rw [← hrange]
        exact ⟨i, rfl⟩
      exact hi⟩
  have hginj : Function.Injective g := by
    intro i j hij
    have hf : f i = f j := by
      simpa [g] using congrArg Subtype.val hij
    exact f.injective hf
  have hgsurj : Function.Surjective g := by
    intro y
    have hyT : y.1 ∈ (T : Set (Fin n)) := y.2
    have hyrange : y.1 ∈ Set.range f := by
      rw [hrange]
      exact hyT
    rcases Set.mem_range.mp hyrange with ⟨i, hi⟩
    refine ⟨i, Subtype.ext ?_⟩
    exact hi
  let eS : Fin 6 ≃ (T : Set (Fin n)) := Equiv.ofBijective g ⟨hginj, hgsurj⟩
  let isoT : G.comap f ≃g G.induce (T : Set (Fin n)) :=
    { toEquiv := eS
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔
          (G.induce (T : Set (Fin n))).Adj (eS i) (eS j)
        change G.Adj (f i) (f j) ↔ G.Adj (eS i).1 (eS j).1
        have hi : (eS i).1 = f i := by rfl
        have hj : (eS j).1 = f j := by rfl
        rw [hi, hj] }
  have hcardT : (G.comap f).edgeFinset.card =
      (G.induce (T : Set (Fin n))).edgeFinset.card := by
    exact isoT.card_edgeFinset_eq
  have hcardT' : (G.comap f).edgeFinset.card =
      (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card := by
    simpa [T] using hcardT
  let isoS : s6c5Graph ≃g G.comap f :=
    { toEquiv := Equiv.refl (Fin 6)
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔ s6c5Graph.Adj i j
        exact residualSixEmbeddingOfC5Iso_graph e i j }
  have hcardS : s6c5Graph.edgeFinset.card =
      (G.comap f).edgeFinset.card := by
    exact isoS.card_edgeFinset_eq
  have hs6 : s6c5Graph.edgeFinset.card = 5 := by decide +kernel
  omega

end Erdos1011
