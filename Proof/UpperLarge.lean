import Erdos1011R5KernelLean4Web
import UpperReduction

/-!
# Residuals of size eight through eleven at orders 76 through 79

Kitamura's support-surplus bounds depend only on the length of a spanning cycle
with isolated vertices. Combining them with Mantel's bound on the residual edges
suffices for these four orders.
-/

namespace Erdos1011
open SimpleGraph

/-- Largest certified support surplus among the possible odd cycles at each residual size. -/
def surplusBudget : ℕ → ℕ
  | 8 => 57
  | 9 => 82
  | 10 => 113
  | 11 => 142
  | _ => 0

/-- Kitamura's bounds for supports independent on a spanning odd cycle with isolated vertices. -/
theorem cycle_surplus_bound {s ℓ : ℕ} (hs : 8 ≤ s) (ht : s ≤ 11)
    (hl : 5 ≤ ℓ) (hlt : ℓ ≤ s) (hodd : Odd ℓ) {A B : Finset (Finset (Fin s))}
    (hA : A ⊆ cycleTypes s ℓ) (hB : B ⊆ cycleTypes s ℓ) (hAB : DegreeCompatible A B) :
    supportSurplus A B ≤ surplusBudget s := by
  obtain ⟨k, hk⟩ := hodd
  interval_cases s
  · obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
    · exact kernel_s8c5_supportSurplus_le_57 hA hB hAB
    · exact (kernel_s8c7_supportSurplus_le_46 hA hB hAB).trans (by decide)
  · obtain rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by omega
    · exact kernel_s9c5_supportSurplus_le_82 hA hB hAB
    · exact (kernel_s9c7_supportSurplus_le_73 hA hB hAB).trans (by decide)
    · exact (kernel_s9c9_supportSurplus_le_60 hA hB hAB).trans (by decide)
  · obtain rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 := by omega
    · exact S10C5.supportSurplus_le_113 hA hB hAB
    · exact (S10C7.supportSurplus_le_107 hA hB hAB).trans (by decide)
    · exact (S10C9.supportSurplus_le_92 hA hB hAB).trans (by decide)
  · obtain rfl | rfl | rfl | rfl : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9 ∨ ℓ = 11 := by omega
    · exact kernel_s11c5_supportSurplus_le_142 hA hB hAB
    · exact (kernel_s11c7_supportSurplus_le_129 hA hB hAB).trans (by decide)
    · exact (kernel_s11c9_supportSurplus_le_116 hA hB hAB).trans (by decide)
    · exact (kernel_c11_supportSurplus_le_103 hA hB hAB).trans (by decide)

/-- At orders 76 through 79 the upper bound holds whenever the extremal residual
has between eight and eleven vertices. -/
theorem upper_of_residual_eight_to_eleven {n : ℕ} (hn : 76 ≤ n) (hn' : n ≤ 79)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, HighExtremalEdgePairs 5 n (H, (a, b)) →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 8 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  let s := (residualSet G u v).ncard
  obtain ⟨ℓ, hℓ, hℓs, odd, f, onto, edges⟩ :=
    kernel_high_five_spanning_odd_cycle hG.1 huv (s := s) rfl
  have compat := degreeCompatible_of_degree_sum_max hG huv hD hA hB
  have surplus := kernel_supportSurplus_le_of_cycle_embedding hG.1.1 f onto edges compat
    (cycle_surplus_bound hs ht hℓ hℓs odd)
  have residualEdges := kernel_residual_edge_bound_of_triangle_free_card hG.1.1 (s := s) rfl
  have graphBound := upper_of_residual_terms hG huv hA hB residualEdges surplus
  have budget : ∀ i j : Fin 4, (76 + i.val - (8 + j.val)) ^ 2 / 4 +
        kernelMantelBudget (8 + j.val) + surplusBudget (8 + j.val) ≤
      (76 + i.val - 6) ^ 2 / 4 + 5 := by decide
  have hs' : 8 ≤ s := hs
  have ht' : s ≤ 11 := ht
  have bound := budget ⟨n - 76, by omega⟩ ⟨s - 8, by omega⟩
  dsimp only at bound
  rw [show 76 + (n - 76) = n by omega, show 8 + (s - 8) = s by omega] at bound
  exact graphBound.trans bound

run_cmd R5Kernel.checkStandardAxioms ``upper_of_residual_eight_to_eleven

end Erdos1011
