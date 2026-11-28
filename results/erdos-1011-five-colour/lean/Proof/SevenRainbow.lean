module

public import SevenRainbowData
public import SevenModels

/-! All eight possible high-chromatic seven-vertex residuals have residual edge count
plus support surplus at most 21. The branches use proper three-colourings of the residual. -/

@[expose] public section

namespace Erdos1011.Packing.SevenRainbow

open Erdos1011.Extension.SevenModels

set_option maxRecDepth 8192

private def verified (t : Fin 8) : Bool :=
  let H := core t
  check H H.edgeFinset.card 21 (supports H) (rows t) (depth t) (root t) ∅ ∅

private theorem model0 : verified 0 = true := by decide +kernel
private theorem model1 : verified 1 = true := by decide +kernel
private theorem model2 : verified 2 = true := by decide +kernel
private theorem model3 : verified 3 = true := by decide +kernel
private theorem model4 : verified 4 = true := by decide +kernel
private theorem model5 : verified 5 = true := by decide +kernel
private theorem model6 : verified 6 = true := by decide +kernel
private theorem model7 : verified 7 = true := by decide +kernel

private theorem all_models (t : Fin 8) : verified t = true := by
  fin_cases t
  · exact model0
  · exact model1
  · exact model2
  · exact model3
  · exact model4
  · exact model5
  · exact model6
  · exact model7

/-- A high-chromatic support family sees all three colours on both sides of any
proper residual colouring. These conditions give the order-independent budget 21. -/
theorem budget (t : Fin 8) {A B : Family} (hA : A ⊆ supports (core t))
    (hB : B ⊆ supports (core t)) (hAB : DegreeCompatible A B)
    (hrA : Rich (core t) A) (hrB : Rich (core t) B) :
    (core t).edgeFinset.card + supportSurplus A B ≤ 21 := by
  have he : ∀ u : Fin 8, (core u).edgeFinset.card ≤ 21 := by decide +kernel
  exact check_sound hA hB hAB hrA hrB (he t) (rows t)
    (Finset.empty_subset A) (Finset.empty_subset B) (all_models t)

end Erdos1011.Packing.SevenRainbow
