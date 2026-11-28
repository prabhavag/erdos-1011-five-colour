module

public import PullSupports
public import UpperReduction

/-! # Three-colour obstructions on each pulled-back support family -/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph

/-- Every three-colouring of the labelled residual has a rainbow support on
the second side. -/
theorem rich_pull_B {n s : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v) (f : Fin s ↪ Fin n)
    (hr : Set.range f = residualSet G u v) (K : SimpleGraph (Fin s))
    (adj : ∀ i j, K.Adj i j ↔ G.Adj (f i) (f j)) (c : K.Coloring (Fin 3)) :
    ∃ I ∈ kernelPullSupportFamilyEmbedding f (supportFamilyB G u v),
      ∀ d : Fin 3, ∃ i ∈ I, c i = d := by
  classical
  have pre (z : residualSet G u v) : ∃ i, f i = (z : Fin n) := by
    change (z : Fin n) ∈ Set.range f
    rw [hr]
    exact z.property
  let inv (z : residualSet G u v) := (pre z).choose
  have hi (z : residualSet G u v) : f (inv z) = (z : Fin n) := (pre z).choose_spec
  let color : (G.induce (residualSet G u v)).Coloring (Fin 3) :=
    Coloring.mk (fun z => c (inv z)) (fun {x y} h => c.valid ((adj _ _).2
      (by
        change G.Adj (x : Fin n) (y : Fin n) at h
        simpa only [hi] using h)))
  obtain ⟨y, hy, hcolors⟩ := exists_rainbow_support hG huv color
  let S := residualTypeFinset G u v y
  have hm : S ∈ supportFamilyB G u v := by
    obtain ⟨z, hz, _⟩ := hcolors 0
    exact mem_supportFamilyB_iff.mpr ⟨y, mem_nonemptyBTypeVertices_iff.mpr
      ⟨hy, ⟨(z : Fin n), hz⟩⟩, rfl⟩
  refine ⟨S.preimage f f.injective.injOn, Finset.mem_image.mpr ⟨S, hm, rfl⟩, ?_⟩
  intro d
  obtain ⟨z, hz, hd⟩ := hcolors d
  refine ⟨inv z, Finset.mem_preimage.mpr ?_, hd⟩
  rw [hi]
  exact mem_residualTypeFinset_iff.mpr hz

/-- Swapping the endpoints gives the same obstruction on the first side. -/
theorem rich_pull_A {n s : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v) (f : Fin s ↪ Fin n)
    (hr : Set.range f = residualSet G u v) (K : SimpleGraph (Fin s))
    (adj : ∀ i j, K.Adj i j ↔ G.Adj (f i) (f j)) (c : K.Coloring (Fin 3)) :
    ∃ I ∈ kernelPullSupportFamilyEmbedding f (supportFamilyA G u v),
      ∀ d : Fin 3, ∃ i ∈ I, c i = d := by
  rw [supportFamilyA_swap_eq_supportFamilyB G v u]
  exact rich_pull_B hG huv.symm f (hr.trans (residualSet_swap G u v).symm) K adj c

end Erdos1011.Extension
