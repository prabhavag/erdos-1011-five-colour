module

public import UniformRows
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-! Numerical uniform-price certificate for the five-cycle and three isolated vertices. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform.EightFive

def items : List ℕ :=
  [1, 2, 4, 5, 8, 9, 10, 16, 18, 20, 32, 33, 34, 36, 37, 40, 41, 42, 48, 50, 52, 64, 65, 66, 68,
    69, 72, 73, 74, 80, 82, 84, 96, 97, 98, 100, 101, 104, 105, 106, 112, 114, 116, 128, 129, 130, 132, 133, 136, 137,
    138, 144, 146, 148, 160, 161, 162, 164, 165, 168, 169, 170, 176, 178, 180, 192, 193, 194, 196, 197, 200, 201, 202, 208, 210,
    212, 224, 225, 226, 228, 229, 232, 233, 234, 240, 242, 244]

abbrev weight := weight8

def costs : Array ℕ :=
  #[0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 170, 10, 0, 0, 0, 0, 153, 137, 10, 0, 0, 0,
    136, 136, 104, 9, 0, 0, 102, 104, 104, 56, 8, 0, 68, 70, 72, 40, 8, 0, 51, 53, 54, 40, 8, 0, 34,
    36, 38, 38, 8]

def prices (r k : ℕ) : ℕ × ℕ :=
  let p := costs[6 * r + k]?.getD 0
  (p / 16, p % 16)

private def batch (b : Nat) := (List.range 16).all fun i => check items weight prices 34 (16 * b + i)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private theorem block0 : batch 0 = true := by decide +kernel
private theorem block1 : batch 1 = true := by decide +kernel
private theorem block2 : batch 2 = true := by decide +kernel
private theorem block3 : batch 3 = true := by decide +kernel
private theorem block4 : batch 4 = true := by decide +kernel
private theorem block5 : batch 5 = true := by decide +kernel
private theorem block6 : batch 6 = true := by decide +kernel
private theorem block7 : batch 7 = true := by decide +kernel
private theorem block8 : batch 8 = true := by decide +kernel
private theorem block9 : batch 9 = true := by decide +kernel
private theorem block10 : batch 10 = true := by decide +kernel
private theorem block11 : batch 11 = true := by decide +kernel
private theorem block12 : batch 12 = true := by decide +kernel
private theorem block13 : batch 13 = true := by decide +kernel
private theorem block14 : batch 14 = true := by decide +kernel
private theorem block15 : batch 15 = true := by decide +kernel

theorem checked (r : Fin 256) : check items weight prices 34 r.val = true := by
  have blocks : ∀ b : Fin 16, batch b.val = true := by
    intro b
    fin_cases b
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
  have h := List.all_eq_true.mp (blocks ⟨r.val / 16, by omega⟩) (r.val % 16)
    (List.mem_range.mpr (by omega))
  simpa [show 16 * (r.val / 16) + r.val % 16 = r.val by omega] using h

end Erdos1011.Packing.Uniform.EightFive
