module

meta import R5Kernel.Audit
public import UniformEightFive
public import UniformMasks

/-! The uniform-price certificate bounds the support surplus on a pentagon with three isolates. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform.EightFive

/-- Two degree-compatible families of independent supports on a pentagon with three isolated
vertices have support surplus at most 34. -/
theorem supportSurplus_le_34 {A B : Finset (Finset (Fin 8))}
    (hA : A ⊆ cycleTypes 8 5) (hB : B ⊆ cycleTypes 8 5) (hcomp : DegreeCompatible A B) :
    supportSurplus A B ≤ 34 := by
  apply supportSurplus_le_of_rows items weight prices (by decide +kernel) (by decide +kernel) _
    (by decide +kernel) checked hA hB hcomp
  intro m
  simp only [cycleTypes, Finset.mem_filter, Finset.mem_univ, true_and]
  revert m
  decide +kernel

run_cmd R5Kernel.checkStandardAxioms ``supportSurplus_le_34

end Erdos1011.Packing.Uniform.EightFive
