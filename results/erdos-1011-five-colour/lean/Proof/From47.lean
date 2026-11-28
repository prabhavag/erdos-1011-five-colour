module

meta import R5Kernel.Audit

public import UpperInterval
public import SevenConclusion
public import EightDenseCatalogue
public import EightHeptagon
public import EightSparse
public import UniformEightFiveGraph
public import Uniform8C7
public import TenPentagon

/-! # The exact five-colour triangle-forcing threshold from order 47

The dense eight-vertex residuals are excluded by explicit three-colourings.
For the larger residuals, the presence or absence of edges outside an odd
cycle bounds either the size of an independent support or the residual edges.
-/

@[expose] public section

namespace Erdos1011.Extension.EightModels
open SimpleGraph

/-- A labelled eight-vertex pentagon is sparse or admits a canonical labelling. -/
def PentagonShape : Prop :=
  ∀ (H : SimpleGraph (Fin 8)) [DecidableRel H.Adj], H.CliqueFree 3 → Erdos1011.cycleGraph 8 5 ≤ H →
    H.edgeFinset.card ≤ 11 ∨
      (∃ (t : Fin 145) (p : Fin 8 ≃ Fin 8), ∀ i j, (core t).Adj i j ↔ H.Adj (p i) (p j))

theorem residual_edges_le_eleven (shape : PentagonShape) {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {u v : Fin n} (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v)
    (hs : (residualSet G u v).ncard = 8) :
    (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card ≤ 11 := by
  classical
  let count := (G.induce (residualFinset G u v : Set (Fin n))).edgeFinset.card
  have labelCount (f : Fin 8 ↪ Fin n) (hr : Set.range f = residualSet G u v) :
      (G.comap f).edgeFinset.card = count := by
    have e : G.comap f ≃g G.induce (Set.range f) := (Embedding.comap f G).isoInduceRange
    rw [show Set.range f = (residualFinset G u v : Set (Fin n)) from
      hr.trans (Set.ext fun _ => mem_residualFinset_iff.symm)] at e
    exact e.card_edgeFinset_eq
  have relabel (f : Fin 8 ↪ Fin n) (hr : Set.range f = residualSet G u v) (p : Fin 8 ≃ Fin 8) :
      Set.range (p.toEmbedding.trans f) = residualSet G u v := by
    rw [← hr]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨p i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨p.symm i, congrArg f (p.apply_symm_apply i)⟩
  have fromCore (f : Fin 8 ↪ Fin n) (hr : Set.range f = residualSet G u v) (t : Fin 145)
      (p : Fin 8 ≃ Fin 8) (adj : ∀ i j, (core t).Adj i j ↔ G.Adj (f (p i)) (f (p j))) :
      count ≤ 11 := by
    let g := p.toEmbedding.trans f
    have hr' := relabel f hr p
    have few := sparse_core hG huv g hr' t adj
    have eq : core t = G.comap g := by
      apply SimpleGraph.ext
      funext i j
      exact propext (adj i j)
    let iso : core t ≃g G.comap g := by rw [eq]
    rw [← labelCount g hr', ← SimpleGraph.Iso.card_edgeFinset_eq (G := core t) (G' := G.comap g) iso]
    exact few
  have fromFive (f : Fin 8 ↪ Fin n) (hr : Set.range f = residualSet G u v)
      (cycle : Erdos1011.cycleGraph 8 5 ≤ G.comap f) : count ≤ 11 := by
    have tf : (G.comap f).CliqueFree 3 := hG.1.comap (Embedding.comap f G).isContained
    rcases shape (G.comap f) tf cycle with few | ⟨t,p,hp⟩
    · rwa [← labelCount f hr]
    · exact fromCore f hr t p hp
  obtain ⟨ℓ, hlo, hhi, ⟨k,hk⟩, f, hr, hcycle⟩ := kernel_high_five_spanning_odd_cycle hG huv hs
  obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
  · exact fromFive f hr (fun {_ _} h => hcycle h)
  · have tf : (G.comap f).CliqueFree 3 := hG.1.comap (Embedding.comap f G).isContained
    rcases split_heptagon (G.comap f) tf (fun {_ _} h => hcycle h) with ⟨p, hp⟩ | ⟨t,p,hp⟩
    · exact fromFive (p.toEmbedding.trans f) (relabel f hr p) (fun {i j} hij => hp i j hij)
    · exact fromCore f hr t p hp

end Erdos1011.Extension.EightModels

namespace Erdos1011.Extension
open SimpleGraph

/-- With an eight-vertex residual, the two parts of the residual contribution
are at most eleven edges and 34 units of support surplus. -/
theorem eight_upper_47_79 (shape : EightModels.PentagonShape) {n : ℕ} (hn : 47 ≤ n) (hn' : n ≤ 79) {H : SimpleGraph (Fin n)}
    {u v : Fin n} (hH : HighExtremal 5 n H) (huv : H.Adj u v)
    (hD : ∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 n →
      degreeSumPair (K, (a, b)) ≤ degreeSumPair (H, (u, v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = 8) : edgeCount H ≤ (n-6)^2/4+5 := by
  classical
  have few := EightModels.residual_edges_le_eleven shape hH.1 huv hs
  have compat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨ℓ, hlo, hhi, ⟨k,hk⟩, g, hr', cycle⟩ := kernel_high_five_spanning_odd_cycle hH.1 huv hs
  have q : CycleSurplusBound 8 ℓ 34 := by
    obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
    · exact fun ha hb hc => Packing.Uniform.EightFive.supportSurplus_le_34 ha hb hc
    · exact fun ha hb hc => (Packing.Uniform.Uniform8C7.surplus ha hb hc).trans (by decide)
  have sur := kernel_supportSurplus_le_of_cycle_embedding hH.1.1 g hr' cycle compat
    (fun {A B} ha hb hc => q ha hb hc)
  have bound := upper_of_residual_terms hH huv hA hB few sur
  rw [hs] at bound
  have tab : ∀ k : Fin 33, (47 + k.val - 8)^2/4 + 11 + 34 ≤ (47 + k.val - 6)^2/4+5 := by decide
  have row := tab ⟨n-47,by omega⟩
  dsimp only at row
  rw [show 47 + (n-47) = n by omega] at row
  omega

run_cmd R5Kernel.checkStandardAxioms ``eight_upper_47_79

end Erdos1011.Extension

namespace Erdos1011.Five

/-- For every $n\ge47$, the sparse-or-canonical classification gives the five-colour threshold $\lfloor(n-6)^2/4\rfloor+6$. -/
theorem exact_ge47_of_shape (shape : Extension.EightModels.PentagonShape) {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (thresholds 5 n) ((n - 6)^2 / 4 + 6) := by
  by_cases h : 76 ≤ n
  · exact exact_ge76 h
  apply (isLeast_iff_edge_bound (n := n) (by omega)).2
  intro G ht hχ
  change edgeCount G ≤ _
  by_contra! hbad
  obtain ⟨H, u, v, hH, huv, hD, hA, hB, hlo, hhi, hlarge⟩ :=
    exists_residual_seven_to_eleven_of_counterexample (G := G) ⟨ht, hχ⟩ hbad
  by_cases hs : (residualSet H u v).ncard = 7
  · exact hlarge.not_ge (Extension.seven_upper_38_79 (by omega) (by omega) hH huv hD hA hB hs)
  by_cases h8 : (residualSet H u v).ncard = 8
  · exact hlarge.not_ge (Extension.eight_upper_47_79 shape (by omega) (by omega) hH huv hD hA hB h8)
  apply hlarge.not_ge
  apply Extension.upper_47_of_pentagon_exception hn (by omega) _ hH huv hD hA hB (by omega) hhi
  intro _ K _ tri cycle edges A B ha hb comp
  exact (Extension.ten_pentagon_surplus K tri cycle edges A B ha hb comp).trans (by decide)

run_cmd R5Kernel.checkStandardAxioms ``exact_ge47_of_shape


/-- For every $n\ge47$, the least edge count forcing a triangle among graphs on
$n$ vertices of chromatic number at least five is $\lfloor(n-6)^2/4\rfloor+6$. -/
theorem exact_ge47 {n : ℕ} (hn : 47 ≤ n) :
    IsLeast (thresholds 5 n) ((n - 6)^2 / 4 + 6) := by
  apply exact_ge47_of_shape _ hn
  intro H _ ht hc
  exact Extension.EightModels.small_or_core_of_pentagon H ht hc

run_cmd R5Kernel.checkStandardAxioms ``exact_ge47

end Erdos1011.Five
