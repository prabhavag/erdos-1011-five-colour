module

public import ResidualColoring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

/-!
# Dense seven-vertex residuals containing a pentagon

A triangle-free seven-vertex residual containing a pentagon has at most
eight edges if the ambient graph requires five colours. A labelled pentagon
is induced. The remaining eleven adjacency bits determine the residual.
-/

@[expose] public section

namespace Erdos1011.Extension.SevenDense

open SimpleGraph

def link (a b : Fin 32) (joined : Bool) (i j : Fin 7) : Prop :=
  i < j ∧ (if j.val < 5 then (j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 4))
    else if i.val < 5 then (if j.val = 5 then a.val.testBit i.val else b.val.testBit i.val)
    else joined)

instance (a b : Fin 32) (j : Bool) : DecidableRel (link a b j) :=
  fun _ _ => by unfold link; infer_instance

def model (a b : Fin 32) (j : Bool) : SimpleGraph (Fin 7) :=
  fromRel (link a b j)

instance modelAdj (a b : Fin 32) (j : Bool) : DecidableRel (model a b j).Adj :=
  fun i k => inferInstanceAs (Decidable (i ≠ k ∧ (link a b j i k ∨ link a b j k i)))

/-- A finite colouring certificate, or a triangle that rules out the bit pattern. -/
inductive Entry where
  | few
  | triangle (x y z : Fin 7)
  | coloring (c : Fin 7 → Fin 3)


private def entries : Array Entry := #[
  .few,
  .triangle 0 1 6,
  .triangle 1 2 6,
  .triangle 2 3 6,
  .triangle 0 4 6,
  .triangle 3 4 6,
  .triangle 0 5 6,
  .triangle 1 5 6,
  .triangle 0 1 5,
  .triangle 2 5 6,
  .triangle 1 2 5,
  .triangle 3 5 6,
  .triangle 2 3 5,
  .triangle 4 5 6,
  .triangle 0 4 5,
  .triangle 3 4 5,
  .coloring ![0, 1, 0, 1, 2, 2, 1],
  .coloring ![0, 1, 0, 1, 2, 2, 2],
  .coloring ![0, 1, 0, 1, 2, 2, 0],
  .coloring ![0, 1, 0, 1, 2, 0, 1],
  .coloring ![0, 1, 0, 1, 2, 0, 2],
  .coloring ![0, 1, 0, 1, 2, 0, 0],
  .coloring ![0, 1, 0, 1, 2, 1, 1],
  .coloring ![0, 1, 0, 1, 2, 1, 2],
  .coloring ![0, 1, 0, 1, 2, 1, 0]]

private def codes : Array (Array Nat) := #[
  #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 4, 4, 0, 0, 1, 1, 0, 0, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[0, 0, 0, 6, 0, 0, 1, 1, 0, 0, 16, 6, 2, 2, 1, 1, 0, 0, 17, 6, 18, 18, 1, 1, 3, 3, 3, 6, 2, 2, 1, 1, 0, 0, 4, 4, 0, 18, 1, 1, 16, 16, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[0, 0, 0, 0, 0, 7, 1, 1, 0, 0, 0, 19, 2, 2, 1, 1, 0, 0, 20, 20, 21, 7, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 4, 4, 21, 7, 1, 1, 19, 19, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 7, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[0, 0, 0, 0, 0, 0, 1, 1, 0, 9, 22, 9, 2, 2, 1, 1, 0, 0, 23, 23, 0, 24, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 4, 4, 24, 24, 1, 1, 22, 9, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[0, 0, 23, 6, 0, 24, 1, 1, 22, 9, 22, 6, 2, 2, 1, 1, 23, 23, 23, 6, 23, 24, 1, 1, 3, 3, 3, 6, 2, 2, 1, 1, 24, 24, 4, 4, 24, 24, 1, 1, 22, 9, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 16, 16, 2, 2, 1, 1, 0, 11, 17, 11, 18, 11, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0, 4, 4, 18, 18, 1, 1, 0, 16, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[0, 0, 17, 6, 18, 18, 1, 1, 16, 16, 16, 6, 2, 2, 1, 1, 17, 11, 17, 6, 18, 11, 1, 1, 3, 3, 3, 6, 2, 2, 1, 1, 0, 18, 4, 4, 18, 18, 1, 1, 16, 16, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[0, 0, 20, 20, 21, 7, 1, 1, 0, 19, 20, 19, 2, 2, 1, 1, 20, 11, 20, 11, 21, 7, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 21, 19, 4, 4, 21, 7, 1, 1, 19, 19, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 7, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[12, 12, 12, 12, 12, 12, 1, 1, 12, 12, 12, 12, 2, 2, 1, 1, 12, 12, 12, 12, 12, 12, 1, 1, 12, 12, 12, 12, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1],
  #[12, 12, 12, 6, 12, 12, 1, 1, 12, 12, 12, 6, 2, 2, 1, 1, 12, 12, 12, 6, 12, 12, 1, 1, 12, 12, 12, 6, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1],
  #[10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 19, 19, 2, 2, 1, 1, 0, 0, 0, 20, 21, 20, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 0, 13, 4, 4, 21, 13, 1, 1, 19, 13, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1],
  #[0, 0, 0, 20, 21, 7, 1, 1, 19, 19, 19, 19, 2, 2, 1, 1, 20, 20, 20, 20, 21, 7, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 21, 13, 4, 4, 21, 7, 1, 1, 19, 13, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 7, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[0, 0, 23, 23, 24, 24, 1, 1, 22, 9, 22, 9, 2, 2, 1, 1, 0, 23, 23, 23, 24, 24, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 24, 13, 4, 4, 24, 13, 1, 1, 22, 9, 4, 4, 2, 2, 1, 1, 5, 5, 4, 4, 5, 5, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1],
  #[10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[15, 15, 15, 15, 15, 15, 1, 1, 15, 15, 15, 15, 2, 2, 1, 1, 15, 15, 15, 15, 15, 15, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 15, 15, 4, 4, 15, 15, 1, 1, 15, 15, 4, 4, 2, 2, 1, 1, 15, 15, 4, 4, 15, 15, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1],
  #[15, 15, 15, 15, 15, 7, 1, 1, 15, 15, 15, 15, 2, 2, 1, 1, 15, 15, 15, 15, 15, 7, 1, 1, 3, 3, 3, 3, 2, 2, 1, 1, 15, 15, 4, 4, 15, 7, 1, 1, 15, 15, 4, 4, 2, 2, 1, 1, 15, 15, 4, 4, 15, 7, 1, 1, 3, 3, 4, 4, 2, 2, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8],
  #[12, 12, 12, 12, 12, 12, 1, 1, 12, 12, 12, 12, 2, 2, 1, 1, 12, 12, 12, 12, 12, 12, 1, 1, 12, 12, 12, 12, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1, 12, 12, 4, 4, 12, 12, 1, 1, 12, 12, 4, 4, 2, 2, 1, 1],
  #[14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1, 14, 14, 14, 14, 14, 14, 1, 1],
  #[10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 10, 10, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1, 10, 10, 4, 4, 10, 10, 1, 1],
  #[8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]]

private def entry (a b : Fin 32) (j : Bool) : Entry :=
  let row := codes[a.val]!
  let index := row[2 * b.val + j.toNat]!
  (entries[index]?).getD .few

private def rainbowOK (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] (c : Fin 7 → Fin 3) :=
  (∀ x y, H.Adj x y → c x ≠ c y) ∧
  ∀ x y z, c x = 0 → c y = 1 → c z = 2 → H.Adj x y ∨ H.Adj x z ∨ H.Adj y z

/-- In the eight-edge case every independent set has size at most three. -/
def sparse (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] : Prop :=
  H.edgeFinset.card ≤ 7 ∨ (H.edgeFinset.card ≤ 8 ∧
    ∀ I : Finset (Fin 7), H.IsIndepSet (I : Set (Fin 7)) → I.card ≤ 3)

private def good (a b : Fin 32) (j : Bool) : Prop :=
  let H := model a b j
  match entry a b j with
  | .few => sparse H
  | .triangle x y z => H.Adj x y ∧ H.Adj x z ∧ H.Adj y z
  | .coloring c => rainbowOK H c

private instance (a b : Fin 32) (j : Bool) : Decidable (good a b j) := by
  unfold good
  cases entry a b j <;> dsimp [rainbowOK, sparse] <;> infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem all_good (a b : Fin 32) (j : Bool) : good a b j := by
  revert b j
  fin_cases a <;> decide +kernel

private def pack (g : Fin 5 → Bool) : Fin 32 :=
  (BitVec.ofBoolListLE (List.ofFn g)).toFin

private theorem pack_bit (g : Fin 5 → Bool) (i : Fin 5) :
    (pack g).val.testBit i.val = g i := by
  change (BitVec.ofBoolListLE (List.ofFn g)).getLsbD i = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

private def inc (i : Fin 5) : Fin 7 := i.castLE (by decide)


/-- A labelled pentagon and the neighbourhoods of the two remaining vertices determine the graph. -/
theorem representation (H : SimpleGraph (Fin 7)) [DecidableRel H.Adj] (ht : H.CliqueFree 3)
    (h01 : H.Adj 0 1) (h12 : H.Adj 1 2) (h23 : H.Adj 2 3) (h34 : H.Adj 3 4) (h04 : H.Adj 0 4) :
    ∃ a b j, H = model a b j := by
  let a := pack fun i => decide (H.Adj (inc i) 5)
  let b := pack fun i => decide (H.Adj (inc i) 6)
  let j := decide (H.Adj 5 6)
  refine ⟨a, b, j, ?_⟩
  have h02 : ¬ H.Adj 0 2 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h, h01, h12.symm⟩)
  have h03 : ¬ H.Adj 0 3 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h, h04, h34⟩)
  have h13 : ¬ H.Adj 1 3 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h, h12, h23.symm⟩)
  have h14 : ¬ H.Adj 1 4 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h, h01.symm, h04.symm⟩)
  have h24 : ¬ H.Adj 2 4 := fun h => ht _ (is3Clique_triple_iff.mpr ⟨h, h23, h34.symm⟩)
  have da (i : Fin 5) : a.val.testBit i.val = decide (H.Adj (inc i) 5) := pack_bit _ _
  have db (i : Fin 5) : b.val.testBit i.val = decide (H.Adj (inc i) 6) := pack_bit _ _
  apply SimpleGraph.ext
  funext x y
  apply propext
  have ordered (x y : Fin 7) (hlt : x < y) : H.Adj x y ↔ (model a b j).Adj x y := by
    fin_cases x <;> fin_cases y <;> try (exfalso; revert hlt; decide)
    · exact iff_of_true h01 (by simp [model, fromRel_adj, link])
    · exact iff_of_false h02 (by simp [model, fromRel_adj, link])
    · exact iff_of_false h03 (by simp [model, fromRel_adj, link])
    · exact iff_of_true h04 (by simp [model, fromRel_adj, link])
    · change H.Adj 0 5 ↔ _
      have bit := da 0
      change a.val.testBit 0 = decide (H.Adj 0 5) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 0 6 ↔ _
      have bit := db 0
      change b.val.testBit 0 = decide (H.Adj 0 6) at bit
      simp [model, fromRel_adj, link, bit]
    · exact iff_of_true h12 (by simp [model, fromRel_adj, link])
    · exact iff_of_false h13 (by simp [model, fromRel_adj, link])
    · exact iff_of_false h14 (by simp [model, fromRel_adj, link])
    · change H.Adj 1 5 ↔ _
      have bit := da 1
      change a.val.testBit 1 = decide (H.Adj 1 5) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 1 6 ↔ _
      have bit := db 1
      change b.val.testBit 1 = decide (H.Adj 1 6) at bit
      simp [model, fromRel_adj, link, bit]
    · exact iff_of_true h23 (by simp [model, fromRel_adj, link])
    · exact iff_of_false h24 (by simp [model, fromRel_adj, link])
    · change H.Adj 2 5 ↔ _
      have bit := da 2
      change a.val.testBit 2 = decide (H.Adj 2 5) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 2 6 ↔ _
      have bit := db 2
      change b.val.testBit 2 = decide (H.Adj 2 6) at bit
      simp [model, fromRel_adj, link, bit]
    · exact iff_of_true h34 (by simp [model, fromRel_adj, link])
    · change H.Adj 3 5 ↔ _
      have bit := da 3
      change a.val.testBit 3 = decide (H.Adj 3 5) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 3 6 ↔ _
      have bit := db 3
      change b.val.testBit 3 = decide (H.Adj 3 6) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 4 5 ↔ _
      have bit := da 4
      change a.val.testBit 4 = decide (H.Adj 4 5) at bit
      simp [model, fromRel_adj, link, bit]
    · change H.Adj 4 6 ↔ _
      have bit := db 4
      change b.val.testBit 4 = decide (H.Adj 4 6) at bit
      simp [model, fromRel_adj, link, bit]
    · simp [model, fromRel_adj, link, j]
  rcases lt_trichotomy x y with h | rfl | h
  · exact ordered _ _ h
  · simp
  · simpa only [H.adj_comm y, (model a b j).adj_comm y] using ordered _ _ h


/-- A triangle-free labelled pentagon extension with more than eight edges
admits a three-colouring for which every rainbow triple contains an edge. -/
theorem small_or_coloring (H : SimpleGraph (Fin 7)) [d : DecidableRel H.Adj] (ht : H.CliqueFree 3)
    (h01 : H.Adj 0 1) (h12 : H.Adj 1 2) (h23 : H.Adj 2 3) (h34 : H.Adj 3 4)
    (h04 : H.Adj 0 4) :
    sparse H ∨ ∃ c : Fin 7 → Fin 3, (∀ i j, H.Adj i j → c i ≠ c j) ∧
      ∀ i j k, c i = (0 : Fin 3) → c j = 1 → c k = 2 → H.Adj i j ∨ H.Adj i k ∨ H.Adj j k := by
  obtain ⟨a, b, j, rfl⟩ := representation H ht h01 h12 h23 h34 h04
  have hs := all_good a b j
  unfold good at hs
  dsimp only at hs
  generalize he : entry a b j = t at hs
  cases t with
  | few =>
    left
    unfold sparse
    rw [Subsingleton.elim d (modelAdj a b j)]
    exact hs
  | triangle i k l => exact (ht _ (is3Clique_triple_iff.mpr hs)).elim
  | coloring c => exact Or.inr ⟨c, hs⟩

/-- A seven-vertex residual with a pentagon has at most eight edges in any
triangle-free graph requiring five colours. -/
theorem sparse_residual {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hχ : 5 ≤ G.chromaticNumber) (u v : V) (f : Fin 7 ↪ V)
    (cover : ∀ x, ¬ G.Adj u x → ¬ G.Adj v x → ∃ i, f i = x)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3))
    (h34 : G.Adj (f 3) (f 4)) (h04 : G.Adj (f 0) (f 4)) :
    sparse (G.comap f) := by
  have htf : (G.comap f).CliqueFree 3 := CliqueFree.comap (Embedding.comap f G).isContained ht
  rcases small_or_coloring (G.comap f) htf h01 h12 h23 h34 h04 with hs | ⟨c, hp, hr⟩
  · exact hs
  · have h4 := colorable_of_rainbow_edge G ht u v f cover c hp hr
    exact False.elim ((show ¬(5 : ℕ∞) ≤ 4 by decide) (hχ.trans h4.chromaticNumber_le))

/-- A seven-vertex residual with a pentagon has at most eight edges in any
triangle-free graph requiring five colours. -/
theorem edges_le_eight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hχ : 5 ≤ G.chromaticNumber) (u v : V) (f : Fin 7 ↪ V)
    (cover : ∀ x, ¬ G.Adj u x → ¬ G.Adj v x → ∃ i, f i = x)
    (h01 : G.Adj (f 0) (f 1)) (h12 : G.Adj (f 1) (f 2)) (h23 : G.Adj (f 2) (f 3))
    (h34 : G.Adj (f 3) (f 4)) (h04 : G.Adj (f 0) (f 4)) :
    (G.comap f).edgeFinset.card ≤ 8 := by
  rcases sparse_residual G ht hχ u v f cover h01 h12 h23 h34 h04 with hs | hs
  · omega
  · exact hs.1

end Erdos1011.Extension.SevenDense
