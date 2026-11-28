module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Set.Card

/-!
# The five-colour case of Erdős problem 1011

Erdős asks how many edges force a triangle in a finite simple graph with a given
lower bound on its chromatic number. For chromatic number at least five, Kenta
Kitamura proved the threshold formula for every order from 80 onward. This result
extends that formula to orders 47 through 79.
-/

public section

/-- For every $n\ge 47$, the least number of edges forcing a triangle in an
$n$-vertex graph of chromatic number at least five is $\lfloor(n-6)^2/4\rfloor+6$.
Leastness also asserts sharpness: some triangle-free graph in this class has
exactly one fewer edge. -/
theorem Erdos1011.Five.sharp_triangle_threshold {n : ℕ} (hn : 47 ≤ n) :
    IsLeast {m : ℕ | ∀ G : SimpleGraph (Fin n),
      m ≤ G.edgeSet.ncard → (5 : ℕ) ≤ G.chromaticNumber → ¬ G.CliqueFree 3}
      ((n - 6) ^ 2 / 4 + 6) := by
  sorry
