module

public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Canonical eight-vertex residuals. The first 142 contain the labelled pentagon
on 0 through 4. The last three consist of the seven-cycle and an eighth vertex
with zero, one, or two cycle neighbours at cyclic distance two. -/

@[expose] public section

namespace Erdos1011.Extension.EightModels

def catalogue : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0,0,0,0), (0,0,0,1), (0,0,0,3), (0,0,1,0), (0,0,1,1), (0,0,1,2),
  (0,0,1,3), (0,0,1,6), (0,0,5,0), (0,0,5,1), (0,0,5,2), (0,0,5,3),
  (0,0,5,6), (0,1,1,0), (0,1,1,1), (0,1,1,3), (0,1,2,0), (0,1,2,1),
  (0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,4,0), (0,1,4,1), (0,1,4,3),
  (0,1,4,4), (0,1,4,5), (0,1,5,0), (0,1,5,1), (0,1,5,2), (0,1,5,3),
  (0,1,10,0), (0,1,10,1), (0,1,10,2), (0,1,10,3), (0,1,10,4), (0,1,10,5),
  (0,1,10,6), (0,1,18,0), (0,1,18,1), (0,1,18,2), (0,1,18,3), (0,1,18,4),
  (0,1,18,5), (0,1,18,6), (0,5,5,0), (0,5,5,1), (0,5,5,3), (0,5,9,0),
  (0,5,9,1), (0,5,9,3), (0,5,10,0), (0,5,10,1), (0,5,10,3), (0,5,10,4),
  (0,5,10,5), (1,1,1,0), (1,1,2,0), (1,1,2,2), (1,1,2,6), (1,1,4,0),
  (1,1,4,2), (1,1,4,6), (1,1,5,0), (1,1,10,0), (1,1,10,2), (1,1,10,6),
  (1,1,18,0), (1,1,18,2), (1,1,18,6), (1,2,4,0), (1,2,4,1), (1,2,4,2),
  (1,2,4,3), (1,2,4,5), (1,2,5,0), (1,2,5,1), (1,2,5,4), (1,2,5,5),
  (1,2,8,0), (1,2,8,1), (1,2,8,2), (1,2,8,3), (1,2,8,6), (1,2,9,0),
  (1,2,9,1), (1,2,9,4), (1,2,9,5), (1,2,20,0), (1,2,20,1), (1,2,20,2),
  (1,2,20,3), (1,2,20,6), (1,4,5,0), (1,4,5,1), (1,4,9,0), (1,4,9,1),
  (1,4,9,4), (1,4,9,5), (1,4,10,0), (1,4,10,1), (1,4,10,2), (1,4,10,3),
  (1,4,10,4), (1,4,10,5), (1,4,10,6), (1,5,5,0), (1,5,9,0), (1,5,10,0),
  (1,5,10,2), (1,5,10,4), (1,5,10,6), (1,5,18,0), (1,5,18,2), (1,5,18,4),
  (1,5,18,6), (1,5,20,0), (1,5,20,2), (1,10,10,0), (1,10,10,1), (1,10,10,3),
  (1,10,18,0), (1,10,18,1), (1,10,18,2), (1,10,18,3), (1,10,20,0), (1,10,20,1),
  (1,10,20,3), (1,10,20,4), (1,10,20,5), (1,18,18,0), (1,18,18,1), (1,18,18,3),
  (5,5,5,0), (5,5,9,0), (5,5,10,0), (5,5,10,2), (5,5,10,6), (5,9,10,0),
  (5,9,10,2), (5,9,18,0), (5,9,18,2), (5,9,18,6)]

/-- Cycle neighbourhoods of vertices 5, 6 and 7, then the three outside edges
in the order (5,6), (5,7), (6,7). -/
def parameters (t : Fin 142) : ℕ × ℕ × ℕ × ℕ := catalogue[t.val]?.getD default

def pentagonLink (a b c f : ℕ) (i j : Fin 8) : Prop :=
  i < j ∧ (if j.val < 5 then j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 4)
    else if i.val < 5 then (if j.val = 5 then a else if j.val = 6 then b else c).testBit i.val
    else f.testBit (if i.val = 5 then j.val - 6 else 2))

instance (a b c f : ℕ) : DecidableRel (pentagonLink a b c f) := fun i j ↦ by
  unfold pentagonLink
  infer_instance

def pentagon (a b c f : ℕ) : SimpleGraph (Fin 8) := SimpleGraph.fromRel (pentagonLink a b c f)

instance pentagonAdj (a b c f : ℕ) : DecidableRel (pentagon a b c f).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (pentagonLink a b c f i j ∨ pentagonLink a b c f j i)))

def heptagonLink (m : ℕ) (i j : Fin 8) : Prop :=
  i < j ∧ (if j.val < 7 then j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 6)
    else m.testBit i.val)

instance (m : ℕ) : DecidableRel (heptagonLink m) := fun i j ↦ by
  unfold heptagonLink
  infer_instance

def heptagon (m : ℕ) : SimpleGraph (Fin 8) := SimpleGraph.fromRel (heptagonLink m)

instance heptagonAdj (m : ℕ) : DecidableRel (heptagon m).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (heptagonLink m i j ∨ heptagonLink m j i)))

def core (t : Fin 145) : SimpleGraph (Fin 8) :=
  if h : t.val < 142 then
    let p := parameters ⟨t.val, h⟩
    pentagon p.1 p.2.1 p.2.2.1 p.2.2.2
  else heptagon (if t.val = 142 then 0 else if t.val = 143 then 1 else 5)

instance coreAdj (t : Fin 145) : DecidableRel (core t).Adj := by
  unfold core
  split <;> infer_instance

end Erdos1011.Extension.EightModels
