module

public import UniformMasks
public import Uniform8C7Checked

/-! A uniform price bound for an eight-vertex residual containing a seven-cycle. -/

@[expose] public section

namespace Erdos1011.Packing.Uniform.Uniform8C7

set_option maxRecDepth 300000
set_option maxHeartbeats 0
/-- The largest-tight-set price certificate bounds the support surplus for this cycle. -/
theorem surplus {A B : Finset (Finset (Fin 8))}
    (hA : A ⊆ cycleTypes 8 7) (hB : B ⊆ cycleTypes 8 7) (hAB : DegreeCompatible A B) :
    supportSurplus A B ≤ 31 :=
  supportSurplus_le_of_rows supports weight prices (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) checked hA hB hAB

end Erdos1011.Packing.Uniform.Uniform8C7
