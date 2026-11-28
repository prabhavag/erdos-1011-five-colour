module

public import Erdos1011Ge47

/-! # The sharp triangle-forcing threshold from order 47 -/

public section

/-- The five-colour threshold theorem with its defining graph predicate unfolded. -/
theorem Erdos1011.Five.sharp_triangle_threshold {n : ℕ} (hn : 47 ≤ n) :
    IsLeast {m : ℕ | ∀ G : SimpleGraph (Fin n),
      m ≤ G.edgeSet.ncard → (5 : ℕ) ≤ G.chromaticNumber → ¬ G.CliqueFree 3}
      ((n - 6) ^ 2 / 4 + 6) :=
  Erdos1011.Five.exact_ge47 hn
