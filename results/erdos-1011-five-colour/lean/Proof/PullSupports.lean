module

public import R5Kernel.Probes.CycleSurplusBridge

/-!
# Transporting a bound on residual support families

This uses the support pullback and degree compatibility lemmas from Kenta
Kitamura's Erdős 1011 project. Each pulled-back family consists of
independent subsets of the actual residual graph.
-/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph

/-- The two actual families on the labelled residual preserve independence,
degree compatibility and the value of the support surplus. -/
theorem pulled_support_data {s n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {u v : Fin n} (f : Fin s ↪ Fin n)
    (hcover : Set.range f = residualSet G u v)
    (hcompat : DegreeCompatible (supportFamilyA G u v) (supportFamilyB G u v)) :
    let A := kernelPullSupportFamilyEmbedding f (supportFamilyA G u v)
    let B := kernelPullSupportFamilyEmbedding f (supportFamilyB G u v)
    (∀ I ∈ A, I.Nonempty ∧ (G.comap f).IsIndepSet (I : Set (Fin s))) ∧
    (∀ J ∈ B, J.Nonempty ∧ (G.comap f).IsIndepSet (J : Set (Fin s))) ∧ DegreeCompatible A B ∧
    supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) = supportSurplus A B := by
  classical
  have ma : kernelFamilyMapsToEmbedding f (supportFamilyA G u v) := by
    intro I hI z hz
    obtain ⟨x, _, rfl⟩ := mem_supportFamilyA_iff.mp hI
    rw [hcover]
    exact (mem_residualTypeFinset_iff.mp hz).2
  have mb : kernelFamilyMapsToEmbedding f (supportFamilyB G u v) := by
    intro I hI z hz
    obtain ⟨x, _, rfl⟩ := mem_supportFamilyB_iff.mp hI
    rw [hcover]
    exact (mem_residualTypeFinset_iff.mp hz).2
  let A := kernelPullSupportFamilyEmbedding f (supportFamilyA G u v)
  let B := kernelPullSupportFamilyEmbedding f (supportFamilyB G u v)
  have ha : mapSupportFamilyEmbedding f A = supportFamilyA G u v :=
    kernel_map_pullSupportFamilyEmbedding_eq f ma
  have hb : mapSupportFamilyEmbedding f B = supportFamilyB G u v :=
    kernel_map_pullSupportFamilyEmbedding_eq f mb
  have compat : DegreeCompatible A B :=
    kernel_degreeCompatible_of_mapped_certificate f ha.symm hb.symm hcompat
  refine ⟨?_, ?_, compat, ?_⟩
  · apply kernel_pullSupportFamilyEmbedding_independent_of_graphHom (f := f) (K := G.comap f)
      (H := G) (fun h => h) _ ma
    exact fun _ h => ⟨supportFamilyA_nonempty h, supportFamilyA_independent htri h⟩
  · apply kernel_pullSupportFamilyEmbedding_independent_of_graphHom (f := f) (K := G.comap f)
      (H := G) (fun h => h) _ mb
    exact fun _ h => ⟨supportFamilyB_nonempty h, supportFamilyB_independent htri h⟩
  · exact (congrArg₂ supportSurplus ha.symm hb.symm).trans (supportSurplus_mapSupportFamilyEmbedding f A B)

/-- Transport a bound proved for every compatible pair of families of actual
nonempty independent sets on the residual. -/
theorem bound_of_independent_families {s n q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) {u v : Fin n} (f : Fin s ↪ Fin n)
    (hcover : Set.range f = residualSet G u v)
    (hcompat : DegreeCompatible (supportFamilyA G u v) (supportFamilyB G u v))
    (bound : ∀ (A B : Finset (Finset (Fin s))),
      (∀ I ∈ A, I.Nonempty ∧ (G.comap f).IsIndepSet (I : Set (Fin s))) →
      (∀ J ∈ B, J.Nonempty ∧ (G.comap f).IsIndepSet (J : Set (Fin s))) →
      DegreeCompatible A B → supportSurplus A B ≤ q) :
    supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ q := by
  obtain ⟨ha, hb, hc, he⟩ := pulled_support_data G htri f hcover hcompat
  rw [he]
  exact bound _ _ ha hb hc

end Erdos1011.Extension
