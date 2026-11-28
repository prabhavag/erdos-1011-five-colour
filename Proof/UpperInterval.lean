module

meta import R5Kernel.Audit

public import Lower
public import SevenConclusion
public import UpperOddCycle
public import BinomialPacking
public import BinomialCertificate
public import CycleIndependent
public import UniformEightFiveGraph
public import Uniform8C7

/-! # A uniform bound from order seventy-six

The same residual certificates used at smaller orders give a fixed bound for
each residual size. The available edge margin increases with the ambient order.
-/

@[expose] public section

namespace Erdos1011.Five

private def largeAllowance (s : ℕ) : ℕ :=
  if s = 7 then 21 else if s = 8 then 50 else kernelMantelBudget s + 83

private theorem room {n s : ℕ} (hn : 76 ≤ n) (hs : 7 ≤ s) (ht : s ≤ 11) :
    (n-s)^2/4 + largeAllowance s ≤ (n-6)^2/4 + 5 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  interval_cases s <;> norm_num [largeAllowance, kernelMantelBudget, Nat.add_sub_assoc,
    Nat.add_comm 76 k] <;> ring_nf <;> omega

private theorem binomial_le_83 {s ℓ : ℕ} (hs : 9 ≤ s) (ht : s ≤ 11) (hl : 5 ≤ ℓ)
    (hlt : ℓ ≤ s) (odd : Odd ℓ) : Packing.Uniform.binomialBudget s ℓ ≤ 83 := by
  have table : ∀ i : Fin 3, ∀ j : Fin 4,
      Packing.Uniform.binomialBudget (9+i.val) (5+2*j.val) ≤ 83 := by decide
  obtain ⟨a, ha⟩ := odd
  have t := table ⟨s-9, by omega⟩ ⟨a-2, by omega⟩
  dsimp only at t
  rwa [show 9 + (s-9) = s by omega, show 5 + 2*(a-2) = ℓ by omega] at t

/-- For every order at least 76 the local bounds for each residual size suffice. -/
theorem exact_ge76 {n : ℕ} (hn : 76 ≤ n) :
    IsLeast (thresholds 5 n) ((n-6)^2/4+6) := by
  classical
  apply (isLeast_iff_edge_bound (n := n) (by omega)).2
  intro G ht hχ
  change edgeCount G ≤ _
  by_contra! hbad
  obtain ⟨H,u,v,hH,huv,hD,hA,hB,hlo,hhi,hlarge⟩ :=
    exists_residual_seven_to_eleven_of_counterexample (G := G) ⟨ht,hχ⟩ hbad
  generalize hs : (residualSet H u v).ncard = s at hlo hhi
  suffices estimate : edgeCount H ≤ (n-s)^2/4 + largeAllowance s from
    hlarge.not_ge (estimate.trans (room hn hlo hhi))
  by_cases seven : s = 7
  · rcases seven with rfl
    exact Extension.seven_of_certificate Extension.seven_certificate_21 hH huv hD hA hB hs
  have comp := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨ℓ,hl,hlt,odd,f,onto,cycle⟩ := kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have edges := kernel_residual_edge_bound_of_triangle_free_card hH.1.1 hs
  by_cases eight : s = 8
  · rcases eight with rfl
    have q : CycleSurplusBound 8 ℓ 34 := by
      obtain ⟨k,hk⟩ := odd
      obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
      · exact fun ha hb hc => Packing.Uniform.EightFive.supportSurplus_le_34 ha hb hc
      · exact fun ha hb hc => (Packing.Uniform.Uniform8C7.surplus ha hb hc).trans (by decide)
    have sur := kernel_supportSurplus_le_of_cycle_embedding hH.1.1 f onto cycle comp
      (fun {A B} ha hb hc => q ha hb hc)
    have t := upper_of_residual_terms hH huv hA hB edges sur
    rw [hs] at t
    change edgeCount H ≤ (n - 8)^2/4 + 16 + 34 at t
    change edgeCount H ≤ (n - 8)^2/4 + 50
    omega
  have nine : 9 ≤ s := by omega
  have q : CycleSurplusBound s ℓ 83 := by
    intro A B hA hB hcomp
    exact (Packing.Uniform.supportSurplus_le_of_binomial_rows hA hB hcomp
      (fun _ hi => Extension.cycle_support_card_le (by omega) hhi hl hlt odd hi)
      (Packing.Uniform.certified_binomial_rows nine hhi hl hlt odd)).trans
        (binomial_le_83 nine hhi hl hlt odd)
  have sur := kernel_supportSurplus_le_of_cycle_embedding hH.1.1 f onto cycle comp
    (fun {A B} ha hb hc => q ha hb hc)
  have t := upper_of_residual_terms hH huv hA hB edges sur
  simpa only [hs, largeAllowance, ite_eq_right seven, ite_eq_right eight, Nat.add_assoc] using t

run_cmd R5Kernel.checkStandardAxioms ``exact_ge76

end Erdos1011.Five
