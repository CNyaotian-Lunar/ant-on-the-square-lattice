import AxisExclusion
namespace Ant.Site
open Ant.BV
noncomputable section
def UniformCross (b : Bool) (w h : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ prob critMark (axisCross b (w*n) (h*n))
theorem easy (b : Bool) : UniformCross b 1 6 := by
  refine ⟨seedVal/4,div_pos seedPos (by norm_num),?_⟩
  intro n hn
  rw [one_mul]
  exact easyLower b n hn
theorem hardStrip {b : Bool} (a : UniformCross (!b) 6 1) : StripBound b := by
  obtain ⟨c,h,t⟩ := a
  refine ⟨min c (1/2),lt_min h (by norm_num),lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  intro x n hn f
  apply (shortToEasy critMark x hn f b).trans
  have e := t n hn
  rw [one_mul] at e
  have z : min c (1/2) ≤ c := min_le_left _ _
  cases b
  · simp only [Bool.not_false] at e
    linarith [axisDual critMark n (6*n)]
  · simp only [Bool.not_true] at e
    linarith [axisDual critMark (6*n) n]
theorem byAspect (h : ∀ b, UniformCross b 1 6 → UniformCross b 6 1) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byStrips (hardStrip (h _ (easy _))) (hardStrip (h _ (easy _)))
#print axioms easy
#print axioms byAspect
#check byAspect
end
end Ant.Site
