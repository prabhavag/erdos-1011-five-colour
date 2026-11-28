module

public import R5Kernel.SmallCycleEndpoint
public import ResidualColoring

/-!
# A pentagon in every seven-vertex high-chromatic residual

The bare seven-cycle has a three-colouring in which every rainbow triple
contains an edge. A chord of a seven-cycle creates either a triangle or a
pentagon. Consequently a triangle-free graph requiring five colours has a
pentagon in every seven-vertex residual.
-/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph

private abbrev seven := Erdos1011.cycleGraph 7 7
private abbrev five := Erdos1011.cycleGraph 7 5

/-- Walk four steps along the seven-cycle and use the chord to return. -/
private def rotateSeven (k i : Fin 7) : Fin 7 := k + i

private theorem chords (i j : Fin 7) (hne : i ≠ j) (hn : ¬seven.Adj i j) :
    (∃ k, seven.Adj i k ∧ seven.Adj j k) ∨
    ∃ k : Fin 7, ∀ a b, five.Adj a b →
      seven.Adj (rotateSeven k a) (rotateSeven k b) ∨
      (rotateSeven k a = i ∧ rotateSeven k b = j) ∨
      (rotateSeven k a = j ∧ rotateSeven k b = i) := by
  revert i j hne hn
  decide +kernel

private def cycleColors : Fin 7 → Fin 3 := ![0, 1, 0, 1, 2, 0, 2]

private theorem cycleColors_valid :
    (∀ i j, seven.Adj i j → cycleColors i ≠ cycleColors j) ∧
    ∀ i j k, cycleColors i = 0 → cycleColors j = 1 → cycleColors k = 2 →
      seven.Adj i j ∨ seven.Adj i k ∨ seven.Adj j k := by decide +kernel

/-- Label a seven-vertex residual so that vertices 0 through 4 form a pentagon. -/
theorem pentagon_in_seven {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hG : HighChromaticTriangleFree 5 n G) (huv : G.Adj u v)
    (hs : (residualSet G u v).ncard = 7) :
    ∃ f : Fin 7 ↪ Fin n, Set.range f = residualSet G u v ∧
      ∀ {i j}, (Erdos1011.cycleGraph 7 5).Adj i j → G.Adj (f i) (f j) := by
  classical
  obtain ⟨ℓ, hlo, hhi, ho, f, hr, hcycle⟩ := kernel_high_five_spanning_odd_cycle hG huv hs
  obtain ⟨m, hm⟩ := ho
  obtain rfl | rfl : ℓ = 5 ∨ ℓ = 7 := by omega
  · exact ⟨f, hr, hcycle⟩
  by_cases chord : ∃ i j, G.Adj (f i) (f j) ∧ ¬ seven.Adj i j
  · obtain ⟨i, j, hij, hn⟩ := chord
    have hne : i ≠ j := fun h => hij.ne (congrArg f h)
    rcases chords i j hne hn with ⟨k, hik, hjk⟩ | ⟨k, hk⟩
    · exact (hG.1 _ (is3Clique_triple_iff.mpr ⟨hij, hcycle hik, hcycle hjk⟩)).elim
    · let rot : Fin 7 ≃ Fin 7 := Equiv.addLeft k
      refine ⟨rot.toEmbedding.trans f, ?_, ?_⟩
      · rw [← hr]
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨rot a, rfl⟩
        · rintro ⟨a, rfl⟩
          exact ⟨rot.symm a, congrArg f (rot.apply_symm_apply a)⟩
      · intro a b hab
        change G.Adj (f (rotateSeven k a)) (f (rotateSeven k b))
        rcases hk a b hab with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hcycle h
        · simpa only [hx, hy] using hij
        · simpa only [hx, hy] using hij.symm
  · have back {i j : Fin 7} (h : G.Adj (f i) (f j)) : seven.Adj i j :=
      by_contra fun hn => chord ⟨i, j, h, hn⟩
    have covered (x : Fin n) (hx : ¬G.Adj u x) (hy : ¬G.Adj v x) : ∃ i, f i = x := by
      change x ∈ Set.range f
      rw [hr]
      exact ⟨fun h => hy (by simpa only [h] using huv.symm),
        fun h => hx (by simpa only [h] using huv), hx, hy⟩
    have c4 := colorable_of_rainbow_edge G hG.1 u v f covered cycleColors
      (fun i j h => cycleColors_valid.1 i j (back h)) (by
        intro i j k hi hj hk
        rcases cycleColors_valid.2 i j k hi hj hk with h | h | h
        · exact Or.inl (hcycle h)
        · exact Or.inr (Or.inl (hcycle h))
        · exact Or.inr (Or.inr (hcycle h)))
    exact False.elim ((show ¬ (5 : ℕ∞) ≤ 4 by decide) (hG.2.trans c4.chromaticNumber_le))

end Erdos1011.Extension
