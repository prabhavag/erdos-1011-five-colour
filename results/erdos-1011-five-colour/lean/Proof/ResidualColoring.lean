module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic

/-!
# Colouring exclusions for seven-vertex residuals

A three-colouring of the residual graph extends to a four-colouring of the
whole graph if every independent subset of the residual misses a colour. A
finite witness checks this condition by testing one vertex of each colour.
-/

@[expose] public section

namespace Erdos1011.Extension

open SimpleGraph

/-- Use a new colour on the first independent set and a missing colour on
each vertex of the second independent set. -/
theorem colorable_of_missing {V ι : Type*} (G : SimpleGraph V) (A B : Set V)
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B) (e : ι → V)
    (cover : ∀ v, v ∉ A → v ∉ B → ∃ i, e i = v) (c : ι → Fin 3)
    (proper : ∀ i j, G.Adj (e i) (e j) → c i ≠ c j)
    (missing : ∀ b ∈ B, ∃ k : Fin 3, ∀ i, G.Adj b (e i) → c i ≠ k) :
    G.Colorable 4 := by
  classical
  let outside (v : V) (ha : v ∉ A) (hb : v ∉ B) := (cover v ha hb).choose
  have he v ha hb : e (outside v ha hb) = v := (cover v ha hb).choose_spec
  let color (v : V) := if ha : v ∈ A then Fin.last 3 else
    if hb : v ∈ B then (missing v hb).choose.castSucc else (c (outside v ha hb)).castSucc
  refine ⟨Coloring.mk color ?_⟩
  intro v w hvw
  by_cases va : v ∈ A <;> by_cases wa : w ∈ A
  · exact (hA va wa hvw.ne hvw).elim
  · by_cases wb : w ∈ B
    · simpa only [color, dite_eq_left va, dite_eq_right wa, dite_eq_left wb] using (Fin.castSucc_ne_last _).symm
    · simpa only [color, dite_eq_left va, dite_eq_right wa, dite_eq_right wb] using (Fin.castSucc_ne_last _).symm
  · by_cases vb : v ∈ B
    · simpa only [color, dite_eq_right va, dite_eq_left wa, dite_eq_left vb] using Fin.castSucc_ne_last _
    · simpa only [color, dite_eq_right va, dite_eq_left wa, dite_eq_right vb] using Fin.castSucc_ne_last _
  · by_cases vb : v ∈ B <;> by_cases wb : w ∈ B
    · exact (hB vb wb hvw.ne hvw).elim
    · simpa [color, va, wa, vb, wb] using
        ((missing v vb).choose_spec (outside w wa wb) (by simpa only [he w wa wb] using hvw)).symm
    · simpa [color, va, wa, vb, wb] using
        (missing w wb).choose_spec (outside v va vb) (by simpa only [he v va vb] using hvw.symm)
    · simpa [color, va, wa, vb, wb] using
        proper (outside v va vb) (outside w wa wb) (by simpa only [he v va vb, he w wa wb] using hvw)

/-- A proper three-colouring whose every rainbow triple contains an edge
eliminates the residual in a triangle-free graph of chromatic number at least five. -/
theorem colorable_of_rainbow_edge {V ι : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (u v : V) (e : ι → V) (cover : ∀ x, ¬ G.Adj u x → ¬ G.Adj v x → ∃ i, e i = x)
    (c : ι → Fin 3) (proper : ∀ i j, G.Adj (e i) (e j) → c i ≠ c j)
    (rainbow : ∀ i j k, c i = 0 → c j = 1 → c k = 2 →
      G.Adj (e i) (e j) ∨ G.Adj (e i) (e k) ∨ G.Adj (e j) (e k)) :
    G.Colorable 4 := by
  apply colorable_of_missing G (G.neighborSet u) (G.neighborSet v)
    (G.isIndepSet_neighborSet_of_triangleFree htri u)
    (G.isIndepSet_neighborSet_of_triangleFree htri v) e cover c proper
  intro b _
  by_contra! h
  obtain ⟨i, hi, ci⟩ := h 0
  obtain ⟨j, hj, cj⟩ := h 1
  obtain ⟨k, hk, ck⟩ := h 2
  have hI := G.isIndepSet_neighborSet_of_triangleFree htri b
  rcases rainbow i j k ci cj ck with hij | hik | hjk
  · exact hI hi hj hij.ne hij
  · exact hI hi hk hik.ne hik
  · exact hI hj hk hjk.ne hjk

/-- The adjacency rows are binary masks in the order of the labelled vertices. -/
structure SevenColoring where
  rows : Fin 7 → ℕ
  color : Fin 7 → Fin 3

def SevenColoring.edge (p : SevenColoring) (i j : Fin 7) := (p.rows i).testBit j.val = true

/-- Cycle 7 followed by twelve pentagon extensions, up to dihedral symmetry
and exchange of the two remaining vertices. -/
def excludedSeven : List SevenColoring := [
  ⟨![66, 5, 10, 20, 40, 80, 33], ![0, 1, 0, 1, 2, 0, 2]⟩,
  ⟨![114, 5, 10, 20, 9, 1, 1], ![0, 1, 0, 1, 2, 2, 2]⟩,
  ⟨![50, 69, 10, 20, 9, 65, 34], ![0, 1, 0, 1, 2, 2, 0]⟩,
  ⟨![50, 5, 74, 20, 9, 1, 4], ![0, 1, 0, 1, 2, 2, 1]⟩,
  ⟨![50, 5, 74, 20, 9, 65, 36], ![0, 1, 0, 1, 2, 2, 1]⟩,
  ⟨![114, 5, 74, 20, 9, 1, 5], ![0, 1, 0, 1, 2, 2, 1]⟩,
  ⟨![50, 69, 10, 84, 9, 1, 10], ![0, 1, 0, 1, 2, 2, 0]⟩,
  ⟨![50, 69, 10, 84, 9, 65, 42], ![0, 1, 0, 1, 2, 2, 0]⟩,
  ⟨![50, 69, 10, 20, 73, 65, 50], ![0, 1, 0, 1, 2, 2, 0]⟩,
  ⟨![114, 5, 106, 20, 9, 5, 5], ![0, 1, 0, 1, 2, 1, 1]⟩,
  ⟨![114, 5, 42, 84, 9, 5, 9], ![0, 1, 0, 1, 2, 1, 2]⟩,
  ⟨![50, 69, 42, 84, 9, 5, 10], ![0, 1, 0, 1, 2, 1, 2]⟩,
  ⟨![50, 69, 42, 84, 9, 69, 42], ![0, 1, 0, 1, 2, 1, 0]⟩]

private def SevenColoring.check (p : SevenColoring) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    (!(p.rows i).testBit j.val || p.color i != p.color j) &&
    (List.finRange 7).all fun k =>
      !(p.color i == 0 && p.color j == 1 && p.color k == 2) ||
        (p.rows i).testBit j.val || (p.rows i).testBit k.val || (p.rows j).testBit k.val

private theorem all_checked : excludedSeven.all SevenColoring.check = true := by decide +kernel

/-- None of these thirteen seven-vertex residuals can occur at the chosen
edge of a triangle-free graph of chromatic number at least five. -/
theorem excluded_seven_colorable {V : Type*} (G : SimpleGraph V) (htri : G.CliqueFree 3)
    (u v : V) (p : SevenColoring) (hp : p ∈ excludedSeven) (e : Fin 7 → V)
    (cover : ∀ x, ¬ G.Adj u x → ¬ G.Adj v x → ∃ i, e i = x)
    (adj : ∀ i j, G.Adj (e i) (e j) ↔ p.edge i j) : G.Colorable 4 := by
  have hc := List.all_eq_true.mp all_checked p hp
  simp only [SevenColoring.check, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  apply colorable_of_rainbow_edge G htri u v e cover p.color
  · intro i j hij
    rcases (hc i j).1 with h | h
    · have := (adj i j).mp hij
      simp_all [SevenColoring.edge]
    · exact h
  · intro i j k hi hj hk
    have h := (hc i j).2 k
    simp [hi, hj, hk] at h
    simpa only [adj, SevenColoring.edge, or_assoc] using h

end Erdos1011.Extension
