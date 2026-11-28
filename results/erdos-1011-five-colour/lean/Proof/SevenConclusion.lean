module

meta import R5Kernel.Audit
public import SevenReduction
public import SevenRainbow

/-! # The seven-vertex upper bound for the entire interval from 38 to 79 -/

@[expose] public section

namespace Erdos1011.Extension

theorem seven_certificate_21 : SevenCertificate 21 := by
  intro t A B ha hb hcomp ra rb
  apply Packing.SevenRainbow.budget t (A := A) (B := B) _ _ hcomp ra rb
  · exact fun I hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha I hi⟩
  · exact fun I hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb I hi⟩

/-- A seven-vertex residual satisfies the conjectured upper bound at every
order from 38 to 79, including the lower endpoint. -/
theorem seven_upper_38_79 {n : ℕ} (hn : 38 ≤ n) (hn' : n ≤ 79)
    {H : SimpleGraph (Fin n)} {u v : Fin n} (hH : HighExtremal 5 n H) (huv : H.Adj u v)
    (hD : ∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = 7) : edgeCount H ≤ (n - 6)^2 / 4 + 5 := by
  have h := seven_of_certificate seven_certificate_21 hH huv hD hA hB hs
  have tab : ∀ k : Fin 42, (38 + k.val - 7)^2 / 4 + 21 ≤
      (38 + k.val - 6)^2 / 4 + 5 := by decide +kernel
  have hb := tab ⟨n - 38, by omega⟩
  dsimp only at hb
  rw [show 38 + (n - 38) = n by omega] at hb
  exact h.trans hb

run_cmd R5Kernel.checkStandardAxioms ``seven_upper_38_79

end Erdos1011.Extension
