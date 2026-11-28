module

/- Adapted from Kenta Kitamura’s erdos-1011-lean for the Lean 4.37 module system. -/

public import R5Kernel.Audit
public import R5Kernel.Probes.S11C11EmbeddingBridge
public import R5Kernel.Probes.S11C5CanonicalDefinitions

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

namespace Erdos1011
open scoped BigOperators

theorem kernel_supportSurplus_le_of_cycle_embedding
    {n s ell q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (htri : G.CliqueFree 3)
    (f : Fin s ↪ Fin n)
    (hrange : Set.range f = residualSet G u v)
    (hAdj : ∀ {x y : Fin s}, (cycleGraph s ell).Adj x y →
      G.Adj (f x) (f y))
    (hcompat : DegreeCompatible (supportFamilyA G u v)
      (supportFamilyB G u v))
    (hbound : ∀ {A B : Finset (Finset (Fin s))},
      A ⊆ cycleTypes s ell → B ⊆ cycleTypes s ell →
      DegreeCompatible A B → supportSurplus A B ≤ q) :
    supportSurplus (supportFamilyA G u v)
      (supportFamilyB G u v) ≤ q := by
  classical
  have hmapsA : kernelFamilyMapsToEmbedding f (supportFamilyA G u v) := by
    intro I hI z hz
    rcases mem_supportFamilyA_iff.mp hI with ⟨x, hx, hIx⟩
    subst I
    rw [hrange]
    exact (mem_residualTypeFinset_iff.mp hz).2
  have hmapsB : kernelFamilyMapsToEmbedding f (supportFamilyB G u v) := by
    intro I hI z hz
    rcases mem_supportFamilyB_iff.mp hI with ⟨x, hx, hIx⟩
    subst I
    rw [hrange]
    exact (mem_residualTypeFinset_iff.mp hz).2
  have hAind : ∀ I ∈ supportFamilyA G u v,
      I.Nonempty ∧ G.IsIndepSet (I : Set (Fin n)) := by
    intro I hI
    exact ⟨supportFamilyA_nonempty hI,
      supportFamilyA_independent htri hI⟩
  have hBind : ∀ I ∈ supportFamilyB G u v,
      I.Nonempty ∧ G.IsIndepSet (I : Set (Fin n)) := by
    intro I hI
    exact ⟨supportFamilyB_nonempty hI,
      supportFamilyB_independent htri hI⟩
  let 𝒜 := kernelPullSupportFamilyEmbedding f (supportFamilyA G u v)
  let ℬ := kernelPullSupportFamilyEmbedding f (supportFamilyB G u v)
  have hAmap : mapSupportFamilyEmbedding f 𝒜 =
      supportFamilyA G u v := by
    simpa [𝒜] using kernel_map_pullSupportFamilyEmbedding_eq f hmapsA
  have hBmap : mapSupportFamilyEmbedding f ℬ =
      supportFamilyB G u v := by
    simpa [ℬ] using kernel_map_pullSupportFamilyEmbedding_eq f hmapsB
  have hAU : 𝒜 ⊆ cycleTypes s ell := by
    intro I hI
    have hI' := kernel_pullSupportFamilyEmbedding_independent_of_graphHom
      (f := f) (K := cycleGraph s ell) (H := G)
      hAdj hAind hmapsA I hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'.1, hI'.2⟩
  have hBU : ℬ ⊆ cycleTypes s ell := by
    intro I hI
    have hI' := kernel_pullSupportFamilyEmbedding_independent_of_graphHom
      (f := f) (K := cycleGraph s ell) (H := G)
      hAdj hBind hmapsB I hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI'.1, hI'.2⟩
  have hcomp : DegreeCompatible 𝒜 ℬ := by
    apply kernel_degreeCompatible_of_mapped_certificate f
      (𝒜' := supportFamilyA G u v) (ℬ' := supportFamilyB G u v)
    · exact hAmap.symm
    · exact hBmap.symm
    · exact hcompat
  have hlocal : supportSurplus 𝒜 ℬ ≤ q :=
    hbound hAU hBU hcomp
  calc
    supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) =
        supportSurplus (mapSupportFamilyEmbedding f 𝒜)
          (mapSupportFamilyEmbedding f ℬ) := by rw [hAmap, hBmap]
    _ = supportSurplus 𝒜 ℬ :=
      supportSurplus_mapSupportFamilyEmbedding f 𝒜 ℬ
    _ ≤ q := hlocal

run_cmd R5Kernel.checkStandardAxioms ``kernel_supportSurplus_le_of_cycle_embedding

end Erdos1011
