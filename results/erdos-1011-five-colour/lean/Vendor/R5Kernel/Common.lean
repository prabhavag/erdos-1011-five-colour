module

/- Adapted from Kenta Kitamura’s erdos-1011-lean for the Lean 4.37 module system. -/

public import Lean.Elab.Frontend
public import Lean.Util.CollectAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Tactic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxErrors 1

open Lean Elab Command

def erdos1011_r5_cachedLookup {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) : α :=
  (Array.ofFn f)[i.1]'(by simpa only [Array.size_ofFn] using i.2)

theorem erdos1011_r5_cachedLookup_eq {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    erdos1011_r5_cachedLookup f i = f i := by
  simp [erdos1011_r5_cachedLookup]
