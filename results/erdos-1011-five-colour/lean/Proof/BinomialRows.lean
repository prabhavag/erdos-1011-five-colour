module

public import Mathlib.Data.Nat.Choose.Sum

/-! # Counting the residual price by the sizes of three intersections -/

@[expose] public section

namespace Erdos1011.Packing.Uniform

/-- The excess of a support with $o$ vertices outside the tight union,
$d$ in the union outside the largest tight support, and $k$ in that support. -/
def patternExcess (α a b o d k : ℕ) : ℕ :=
  if d + k = 0 ∨ α < o + d + k then 0
  else 2 * (o + d + k) - (a * d + if k = 0 then 0 else b)

/-- The price of the tight constraints, plus the excess of all supports of
size at most $\alpha$, grouped by their three intersection sizes. -/
def binomialRow (s α r j a b : ℕ) : ℕ :=
  j * (b + a * (r - j)) +
    ∑ o ∈ Finset.range (s - r + 1), (s - r).choose o *
      ∑ d ∈ Finset.range (r - j + 1), (r - j).choose d *
        ∑ k ∈ Finset.range (j + 1), j.choose k * patternExcess α a b o d k

end Erdos1011.Packing.Uniform
