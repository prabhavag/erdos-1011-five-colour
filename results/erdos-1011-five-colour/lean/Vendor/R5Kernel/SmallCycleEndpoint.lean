module

/- Adapted from Kenta Kitamura’s erdos-1011-lean for the Lean 4.37 module system. -/

public import R5Kernel.OddCycleEmbedding

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Erdos1011
open SimpleGraph

/-- No external shape selector: an odd cycle is extracted from high chromaticity. -/
theorem kernel_high_five_spanning_odd_cycle
    {n s : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v)
    (hS : (residualSet G u v).ncard = s) :
    ∃ ell, 5 ≤ ell ∧ ell ≤ s ∧ Odd ell ∧
      ∃ f : Fin s ↪ Fin n, Set.range f = residualSet G u v ∧
        ∀ {x y : Fin s}, (cycleGraph s ell).Adj x y → G.Adj (f x) (f y) := by
  classical
  obtain ⟨hT, z, q, hcyc, hodd⟩ :=
    kernel_r5_odd_cycle_of_high_extremal_residual_card_generic hG huv hS
  let g := kernel_residualEmbeddingOfCardEq (residualFinset G u v) hT
  let : DecidableRel (G.comap g).Adj := Classical.decRel _
  have htri : (G.comap g).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap
      (SimpleGraph.Embedding.comap g G).isContained hG.1
  have hnot3 : q.length ≠ 3 := by
    intro h3
    rcases (is3Clique_iff_exists_cycle_length_three (G := G.comap g)).mpr
      ⟨z, q, hcyc, h3⟩ with ⟨t, ht⟩
    exact htri t ht
  have hlow : 5 ≤ q.length := by
    have h3 := hcyc.three_le_length
    obtain ⟨k, hk⟩ := hodd
    omega
  have hhigh := kernel_r5_odd_cycle_length_le_card q hcyc
  obtain ⟨f, hrange, hAdj⟩ := kernel_r5SpanningEmbeddingOfCycle
    (residualFinset G u v) hT q hcyc rfl hhigh (by omega)
  refine ⟨q.length, hlow, hhigh, hodd, f, ?_, hAdj⟩
  rw [hrange]
  ext x
  exact mem_residualFinset_iff

def kernelMantelBudget (s : ℕ) : ℕ :=
  (s ^ 2 - (s % 2) ^ 2) / 4 + (s % 2).choose 2

theorem kernel_residual_edge_bound_of_triangle_free_card
    {n s : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (htri : G.CliqueFree 3) (hS : (residualSet G u v).ncard = s) :
    ∀ [DecidableRel G.Adj],
      (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤
        kernelMantelBudget s := by
  intro inst
  let S := residualFinset G u v
  have hScard : S.card = s := by
    dsimp [S]
    rw [residualFinset_card_eq_ncard]
    exact hS
  let H := G.induce (S : Set (Fin n))
  have hHtri : H.CliqueFree 3 :=
    htri.comap (SimpleGraph.Embedding.induce (G := G) (S : Set (Fin n))).isContained
  have hbound := SimpleGraph.CliqueFree.card_edgeFinset_le (G := H) (r := 2) hHtri
  simpa [H, S, Fintype.card_coe, hScard, kernelMantelBudget,
    SimpleGraph.turanNumber_eq] using hbound

end Erdos1011
