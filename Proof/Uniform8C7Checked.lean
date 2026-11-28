module

public import UniformRows
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin

/-! Uniform-price certificate for a 7-cycle with 1 isolated vertices.
Every tight union and every possible largest tight support is checked below. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform.Uniform8C7

def supports : List Nat := [1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 32, 33, 34, 36, 37, 40, 41, 42, 64, 66, 68, 72, 74, 80, 82, 84, 128, 129, 130, 132, 133, 136, 137, 138, 144, 145, 146, 148, 149, 160, 161, 162, 164, 165, 168, 169, 170, 192, 194, 196, 200, 202, 208, 210, 212]

def weight (i : Nat) : Nat :=
  let a := i - ((i >>> 1) &&& 21845)
  let b := (a &&& 13107) + ((a >>> 2) &&& 13107)
  let c := (b + (b >>> 4)) &&& 3855
  (c + (c >>> 8)) &&& 255

def digits : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 136, 128, 0, 0, 0, 0, 0, 0, 0, 136, 135, 128, 0, 0, 0, 0, 0, 0, 102, 102, 118, 128, 0, 0, 0, 0, 0, 102, 101, 101, 99, 0, 0, 0, 0, 0, 68, 84, 100, 98, 0, 0, 0, 0, 0, 51, 67, 99, 98, 0, 0, 0, 0, 0, 34, 66, 66, 98, 0, 0, 0, 0]

def prices (r j : Nat) : Nat × Nat :=
  let p := (digits[r * 9 + j]?).getD 0
  (p % 16, p / 16)

set_option maxHeartbeats 0
set_option maxRecDepth 300000

private def batch (b : Nat) : Bool := (List.range 16).all fun i =>
  check supports weight prices 31 (b * 16 + i)

private theorem b0 : batch 0 = true := by decide +kernel
private theorem b1 : batch 1 = true := by decide +kernel
private theorem b2 : batch 2 = true := by decide +kernel
private theorem b3 : batch 3 = true := by decide +kernel
private theorem b4 : batch 4 = true := by decide +kernel
private theorem b5 : batch 5 = true := by decide +kernel
private theorem b6 : batch 6 = true := by decide +kernel
private theorem b7 : batch 7 = true := by decide +kernel
private theorem b8 : batch 8 = true := by decide +kernel
private theorem b9 : batch 9 = true := by decide +kernel
private theorem b10 : batch 10 = true := by decide +kernel
private theorem b11 : batch 11 = true := by decide +kernel
private theorem b12 : batch 12 = true := by decide +kernel
private theorem b13 : batch 13 = true := by decide +kernel
private theorem b14 : batch 14 = true := by decide +kernel
private theorem b15 : batch 15 = true := by decide +kernel

private theorem batches (b : Fin 16) : batch b = true := by
  fin_cases b
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15

theorem checked (r : Fin 256) : check supports weight prices 31 r.val = true := by
  let b : Fin 16 := ⟨r.val / 16, by omega⟩
  have h := List.all_eq_true.mp (batches b) (r.val % 16) (List.mem_range.mpr (by omega))
  have he : b.val * 16 + r.val % 16 = r.val := by dsimp [b]; omega
  simpa only [he] using h

end Erdos1011.Packing.Uniform.Uniform8C7
