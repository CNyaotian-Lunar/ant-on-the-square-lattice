import PinVisit
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem markOrder {b : Bool} {p q : unitInterval} (h : massB p b ≤ massB q b)
    (u : Marks) (i : Point) : config p u i = b → config q u i = b := by
  cases b
  · simp [massB] at h
    simp [config]
    exact fun a => lt_of_le_of_lt (show q ≤ p from (show q.val ≤ p.val by linarith)) a
  · simp [massB] at h
    simp [config]
    exact fun a => le_trans a (show p ≤ q from h)
theorem visitBound {s : Finset Point} {b : Bool} {x i : Point} {k d : ℕ}
    {p q : unitInterval} (h : massB p b ≤ massB q b) (hi : i ∈ s)
    (far : radius x i + d ≤ k ∨ k + d ≤ radius x i) :
    massB q b * prob p (visits s b x k i) ≤ prob q (spans b i d) := by
  have a : prob p (visits s b x k i) ≤ prob q (visits s b x k i) := by
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro u ⟨z,r,t⟩
    refine ⟨z,r,t.mono ?_⟩
    intro j
    by_cases e : j = i
    · simp [put,e]
    by_cases m : j ∈ s
    · simpa [put,e,mask,m] using markOrder h u j
    · simp [put,e,mask,m]
  have pos : 0 ≤ massB q b := by
    cases b
    · exact sub_nonneg.mpr q.property.2
    · exact q.property.1
  apply (mul_le_mul_of_nonneg_left a pos).trans
  rw [pinVisit q b x k hi]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u ⟨z,r,t⟩
  refine ⟨z,t.rev.mono ?_,?_⟩
  · intro j
    by_cases m : j ∈ s
    · simp [mask,m]
    · cases b <;> simp [mask,m]
  · unfold radius at *
    omega
#print axioms visitBound
end
end Ant.Site
