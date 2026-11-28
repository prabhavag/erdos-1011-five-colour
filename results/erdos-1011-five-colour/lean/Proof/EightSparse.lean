module

public import R5Kernel.SmallCycleEndpoint
public import EightModels
public import ResidualColoring

/-! # An eight-vertex catalogue entry with twelve or more edges admits
a three-colouring in which every rainbow triple contains an edge. -/

@[expose] public section

namespace Erdos1011.Extension.EightModels
open SimpleGraph

private def colors : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5556, 0,
  0, 0, 5486, 0, 0, 0, 0, 6285, 0, 0, 0, 6179, 0, 0, 6167, 0,
  5739, 0, 0, 6215, 0, 0, 0, 5556, 5556, 0, 6285, 0, 5450, 5486, 0, 0,
  0]

private def paint (t : Fin 145) (i : Fin 8) : Fin 3 :=
  ⟨((colors[t.val]?.getD 0) / 3^i.val) % 3, by omega⟩

private def good (t : Fin 145) : Prop :=
  (core t).edgeFinset.card ≤ 11 ∨
    ((∀ i j, (core t).Adj i j → paint t i ≠ paint t j) ∧
    ∀ i j k, paint t i = 0 → paint t j = 1 → paint t k = 2 →
      (core t).Adj i j ∨ (core t).Adj i k ∨ (core t).Adj j k)

private instance (t : Fin 145) : Decidable (good t) := by unfold good; infer_instance

set_option maxRecDepth 12000 in
private theorem checked : ∀ t : Fin 145, good t := by decide +kernel

/-- A catalogue entry labelling an eight-vertex residual must have at most eleven edges. -/
theorem sparse_core {n : ℕ} {H : SimpleGraph (Fin n)} {u v : Fin n}
    (hH : HighChromaticTriangleFree 5 n H) (huv : H.Adj u v)
    (f : Fin 8 ↪ Fin n) (hr : Set.range f = residualSet H u v) (t : Fin 145)
    (adj : ∀ i j, (core t).Adj i j ↔ H.Adj (f i) (f j)) : (core t).edgeFinset.card ≤ 11 := by
  rcases checked t with few | ⟨hp, ht⟩
  · exact few
  · have cover (x : Fin n) (hu : ¬ H.Adj u x) (hv : ¬ H.Adj v x) : ∃ i, f i = x := by
      change x ∈ Set.range f
      rw [hr]
      exact ⟨fun eq => hv (by simpa only [eq] using huv.symm),
        fun eq => hu (by simpa only [eq] using huv), hu, hv⟩
    have h4 := colorable_of_rainbow_edge H hH.1 u v f cover (paint t)
      (fun i j h => hp i j ((adj i j).2 h)) (by
        intro i j k hi hj hk
        simpa only [← adj] using ht i j k hi hj hk)
    exact False.elim ((show ¬ (5 : ℕ∞) ≤ 4 by decide) (hH.2.trans h4.chromaticNumber_le))

end Erdos1011.Extension.EightModels
