import EightModels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

/-! # Counting the edges of an eight-vertex pentagon extension -/

namespace Erdos1011.Extension.EightModels
open SimpleGraph

private def bit (m i : ℕ) : ℕ := if m.testBit i then 1 else 0

private def weightThree (m : ℕ) := bit m 0 + bit m 1 + bit m 2

private def weightFive (m : ℕ) := weightThree m + bit m 3 + bit m 4

/-- Five cycle edges, three sets of neighbours on the pentagon, and the three possible
edges between its remaining vertices. -/
def encodedEdgeCount (a b c f : ℕ) :=
  5 + weightFive a + weightFive b + weightFive c + weightThree f

/-- The four population counts give the exact number of edges in the encoded graph. -/
theorem pentagon_edge_count (a b c f : ℕ) :
    (pentagon a b c f).edgeFinset.card = encodedEdgeCount a b c f := by
  have h := (pentagon a b c f).sum_degrees_eq_twice_card_edges
  simp only [degree, neighborFinset_eq_filter, Finset.card_filter, Fin.sum_univ_eight] at h
  norm_num [pentagon, fromRel_adj, pentagonLink, Fin.lt_def, Fin.ext_iff] at h
  norm_num [encodedEdgeCount, weightFive, weightThree, bit]
  omega

end Erdos1011.Extension.EightModels
