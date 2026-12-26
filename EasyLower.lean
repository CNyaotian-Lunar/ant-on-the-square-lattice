import AxisEasy
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem easyLower (b : Bool) (n : ℕ) (hn : 0 < n) :
    seedVal/4 ≤ prob critMark (axisCross b n (6*n)) := by
  have a : seedVal ≤ prob critMark (band b origin n) := by
    cases b
    · exact darkCritical hn
    · exact bandCritical hn
  let U := fun f => {u | shortCross origin n f b (config critMark u)}
  have m : {u | band b origin n (config critMark u)} ⊆
      (U .east ∪ U .west) ∪ (U .north ∪ U .south) := by
    intro u h
    obtain ⟨f,e⟩ := wiredCross hn (bandWired h)
    cases f
    · exact .inl (.inl e)
    · exact .inl (.inr e)
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have k (f) : law.real (U f) ≤ prob critMark (axisCross b n (6*n)) := shortToEasy _ _ hn _ _
  have t := (a.trans (measureReal_mono m (measure_ne_top _ _))).trans (measureReal_union_le _ _)
  linarith only [t,measureReal_union_le (μ := law) (U .east) (U .west),
    measureReal_union_le (μ := law) (U .north) (U .south),k .east,k .west,k .north,k .south]
#print axioms easyLower
end
end Ant.Site
