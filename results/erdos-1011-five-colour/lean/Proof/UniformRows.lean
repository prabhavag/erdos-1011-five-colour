module

public import Mathlib.Data.Nat.Notation

/-! Numerical rows for uniform singleton and largest-support prices. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform

/-- Count the set bits in the low byte by adding counts in pairs, nibbles, then bytes. -/
def weight8 (m : ℕ) : ℕ :=
  let pairs := m - ((m >>> 1) &&& 85)
  let nibbles := (pairs &&& 51) + ((pairs >>> 2) &&& 51)
  (nibbles + (nibbles >>> 4)) &&& 15

/-- Count the set bits in a mask of at most sixteen bits. -/
def weight16 (m : ℕ) : ℕ :=
  let pairs := m - ((m >>> 1) &&& 21845)
  let nibbles := (pairs &&& 13107) + ((pairs >>> 2) &&& 13107)
  let bytes := (nibbles + (nibbles >>> 4)) &&& 3855
  (bytes + (bytes >>> 8)) &&& 255

def outside (r j : ℕ) := r ^^^ (r &&& j)

def residue (w : ℕ → ℕ) (r j a b i : ℕ) : ℕ :=
  if i &&& r = 0 then 0 else
    2 * w i - (a * w (i &&& outside r j) + if i &&& j = 0 then 0 else b)

def row (u : List ℕ) (w : ℕ → ℕ) (r j a b : ℕ) : ℕ :=
  w j * (b + a * w (outside r j)) + (u.map (residue w r j a b)).sum

def check (u : List ℕ) (w : ℕ → ℕ) (prices : ℕ → ℕ → ℕ × ℕ) (q r : ℕ) : Bool :=
  u.all fun j => (j &&& r) != j ||
    let p := prices (w r) (w j)
    decide (row u w r j p.1 p.2 < 2 * (q + 1))

end Erdos1011.Packing.Uniform
