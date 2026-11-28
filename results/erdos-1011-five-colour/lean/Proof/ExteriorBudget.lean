module

meta import R5Kernel.Audit
public import BinomialCertificate
public import BinomialPacking
public import CycleExterior
public import ResidualPricing
public import UpperOddCycle

/-!
# Upper bounds from the exterior of a labelled residual cycle

At orders 48 and 49 the tabulated binomial prices suffice for residuals on nine
or ten vertices after accounting for edges outside a cycle. The degree sum excludes
eleven vertices at those orders. The same split works up to order 79.
-/

@[expose] public section

namespace Erdos1011.Extension
open SimpleGraph
open Packing.Uniform

/-- The support surplus bound for compatible families whose supports all obey the
cardinality cap of the length-`ℓ` cycle model. -/
def CardSurplusBound (s ℓ : ℕ) : Prop :=
  ∀ (A B : Finset (Finset (Fin s))),
    (∀ I ∈ A, I.Nonempty ∧ I.card ≤ s - (ℓ + 1) / 2) →
    (∀ I ∈ B, I.Nonempty ∧ I.card ≤ s - (ℓ + 1) / 2) →
    DegreeCompatible A B → supportSurplus A B ≤ binomialBudget s ℓ

/-- The binomial row certificates apply to all supports of bounded cardinality. -/
theorem binomial_card_bound (s ℓ : ℕ) (hs : 9 ≤ s) (ht : s ≤ 11)
    (hl : 5 ≤ ℓ) (hlt : ℓ ≤ s) (odd : Odd ℓ) : CardSurplusBound s ℓ := by
  classical
  intro A B hA hB hcomp
  apply supportSurplus_le_of_binomial_rows (α := s - (ℓ + 1) / 2) (U := A ∪ B) Finset.subset_union_left
    Finset.subset_union_right hcomp
  · intro I hI
    rcases Finset.mem_union.mp hI with ha | hb
    · exact (hA I ha).2
    · exact (hB I hb).2
  · exact certified_binomial_rows hs ht hl hlt odd

private def nextLength (s ℓ : ℕ) := if ℓ + 2 ≤ s then ℓ + 2 else ℓ

private theorem exterior_table : ∀ i : Fin 33, ∀ j : Fin 3, ∀ k : Fin 4,
    let n := 47 + i.val
    let s := 9 + j.val
    let ℓ := 5 + 2 * k.val
    ℓ ≤ s →
      ((n - s) ^ 2 / 4 + cycleEdgesBudget s ℓ + binomialBudget s (nextLength s ℓ) ≤
          (n - 6) ^ 2 / 4 + 5 ∧
        (n - s) ^ 2 / 4 + (ℓ * (ℓ / 2) / 2 + (s - ℓ) * (ℓ / 2)) + binomialBudget s ℓ ≤
          (n - 6) ^ 2 / 4 + 5) ∨
      n * (n - s) < 4 * ((n - 6) ^ 2 / 4 + 6) ∨ (n = 47 ∧ s = 10 ∧ ℓ = 5) := by decide +kernel

/-- The additional ten-vertex pentagon estimate needed at order 47. -/
def TenPentagonException : Prop :=
  ∀ (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj], H.CliqueFree 3 →
    cycleGraph 10 5 ≤ H → H.edgeFinset.card ≤ 21 → ∀ (A B : Finset (Finset (Fin 10))),
    (∀ I ∈ A, I.Nonempty ∧ H.IsIndepSet (I : Set (Fin 10))) →
    (∀ I ∈ B, I.Nonempty ∧ H.IsIndepSet (I : Set (Fin 10))) →
    DegreeCompatible A B → H.edgeFinset.card + supportSurplus A B ≤ 83

/-- From order 47, the exterior dichotomy handles all larger residuals except
for a single ten-vertex pentagon bound at 47. -/
theorem upper_47_of_pentagon_exception {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 79)
    (exception : n = 47 → TenPentagonException)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, (H, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 9 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 := by
  classical
  generalize scard : (residualSet G u v).ncard = s at hs ht
  obtain ⟨ℓ, hl, hlt, odd, f, onto, edges⟩ := kernel_high_five_spanning_odd_cycle hG.1 huv scard
  obtain ⟨a, ha⟩ := odd
  have table := exterior_table ⟨n - 47, by omega⟩ ⟨s - 9, by omega⟩ ⟨a - 2, by omega⟩
  dsimp only at table
  rw [show 47 + (n - 47) = n by omega, show 9 + (s - 9) = s by omega,
    show 5 + 2 * (a - 2) = ℓ by omega] at table
  rcases table hlt with table | excl | special
  · have compat := degreeCompatible_of_degree_sum_max hG huv hD hA hB
    have price (k : ℕ) (hk : 5 ≤ k) (htk : k ≤ s) (ho : Odd k)
        (cap : ∀ J : Finset (Fin s), (G.comap f).IsIndepSet (J : Set (Fin s)) →
          J.card ≤ s - (k + 1) / 2) :
        supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ binomialBudget s k := by
      apply bound_of_independent_families G hG.1.1 f onto compat
      intro A B hI hJ hcomp
      exact binomial_card_bound s k hs ht hk htk ho A B
        (fun I hi => ⟨(hI I hi).1, cap I (hI I hi).2⟩)
        (fun I hi => ⟨(hJ I hi).1, cap I (hJ I hi).2⟩) hcomp
    have incl : cycleGraph s ℓ ≤ G.comap f := fun _ _ h => edges h
    rcases cycle_exterior_dichotomy (by omega) hlt (G.comap f)
      (hG.1.1.comap (Embedding.comap f G).isContained) incl with cap | small
    · have nextLow : 5 ≤ nextLength s ℓ := by unfold nextLength; split <;> omega
      have nextHigh : nextLength s ℓ ≤ s := by unfold nextLength; split <;> omega
      have nextOdd : Odd (nextLength s ℓ) := by
        unfold nextLength
        split
        · exact ⟨a + 1, by omega⟩
        · exact ⟨a, ha⟩
      have q := price _ nextLow nextHigh nextOdd (by
        intro J hJ
        have h := cap J hJ
        unfold nextLength
        split <;> omega)
      have e := cycle_edge_bound (by omega) ht hG.1 huv scard f onto edges
      have total := upper_of_residual_terms hG huv hA hB e q
      rw [scard] at total
      exact total.trans table.1
    · have q := price ℓ hl hlt ⟨a, ha⟩ (by
        intro J ind
        apply cycle_independent (by omega) hlt
        intro x hx y hy ne edge
        exact ind hx hy ne (incl edge))
      have iso : G.comap f ≃g G.induce (Set.range f) := (Embedding.comap f G).isoInduceRange
      have eq : Set.range f = (residualFinset G u v : Set (Fin n)) :=
        onto.trans (Set.ext fun _ => mem_residualFinset_iff.symm)
      rw [eq] at iso
      have e := iso.card_edgeFinset_eq.ge.trans small
      have total := upper_of_residual_terms hG huv hA hB e q
      rw [scard] at total
      exact total.trans table.2
  · have partition := degreeSumPair_add_residual_ncard_eq_n hG.1.1 huv
    have average := four_mul_edgeCount_le_of_high_extremal_edge hG hD
    rw [show degreeSumPair (G, (u, v)) = n - s by omega] at average
    omega

  · obtain ⟨rfl, rfl, rfl⟩ := special
    have tri : (G.comap f).CliqueFree 3 := hG.1.1.comap (Embedding.comap f G).isContained
    have cycle : cycleGraph 10 5 ≤ G.comap f := fun _ _ e => edges e
    have e : (G.comap f).edgeFinset.card ≤ 21 := edges_of_pentagon (by decide) (by decide) tri cycle
    have bound := upper_of_labelled_residual hG huv hD hA hB scard f onto
      (exception rfl _ tri cycle e)
    exact bound.trans (by decide)

run_cmd R5Kernel.checkStandardAxioms ``upper_47_of_pentagon_exception

/-- Binomial prices with a cardinality cap handle every larger residual from order 48. -/
theorem upper_of_exterior_budgets {n : ℕ} (hn : 48 ≤ n) (hn' : n ≤ 79)
    {G : SimpleGraph (Fin n)} {u v : Fin n} (hG : HighExtremal 5 n G) (huv : G.Adj u v)
    (hD : ∀ H a b, (H, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (H, (a, b)) ≤ degreeSumPair (G, (u, v)))
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : 9 ≤ (residualSet G u v).ncard) (ht : (residualSet G u v).ncard ≤ 11) :
    edgeCount G ≤ (n - 6) ^ 2 / 4 + 5 :=
  upper_47_of_pentagon_exception (by omega) hn' (fun h => by omega) hG huv hD hA hB hs ht

run_cmd R5Kernel.checkStandardAxioms ``upper_of_exterior_budgets

end Erdos1011.Extension
