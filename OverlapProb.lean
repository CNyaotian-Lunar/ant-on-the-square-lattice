import Overlap
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem pulledLikely (p : unitInterval) (b : Bool) (w h : ℕ) {T : Point → Point}
    (j : Function.Injective T) :
    Likely p b (fun ω => axisCross b w h (ω ∘ T)) (prob p (axisCross b w h)) := by
  have d := pullLocal (axisLocal b w h) T
  refine ⟨⟨_,d⟩,?_,measureReal_nonneg,(sameProb p j (axisLocal b w h) d (fun _ => Iff.rfl)).le⟩
  rintro i ω ⟨x,y,l,r,t⟩
  refine ⟨x,y,l,r,t.mono ?_⟩
  intro z
  by_cases a : z ∈ axisBox w h
  · by_cases e : T z = i <;> simp [mask,put,a,e]
  · simp [mask,a]
theorem overlapProb (p : unitInterval) (b : Bool) (k r t h : ℕ) :
    prob p (axisCross b (k+r) h) * prob p (axisCross b (r+t) h) *
      prob p (axisCross b h r) ≤ prob p (axisCross b (k+r+t) h) := by
  have a := pulledLikely p b (k+r) h (T := id) Function.injective_id
  have l := pulledLikely p b (r+t) h (shiftInjective k)
  have m := pulledLikely p b h r ((shiftInjective k).comp Prod.swap_injective)
  apply ((a.both l).both m).bound.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u q
  exact overlap q.1.1 q.1.2 q.2
#print axioms overlapProb
end
end Ant.Site
