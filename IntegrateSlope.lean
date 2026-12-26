import BothArms
namespace Ant.Site
open Real
noncomputable section
theorem expBound {F : ℝ → ℝ} {p s K : ℝ}
    (lt : p < s) (c : ContinuousOn F (Set.Icc p s))
    (endpt : F s ≤ 1)
    (h : ∀ u ∈ Set.Ioo p s, ∃ d, HasDerivAt F d u ∧ K * F u ≤ d) :
    F p ≤ exp (-(K*(s-p))) := by
  let g := fun u => F u * exp (-(K*(u-p)))
  have gc : ContinuousOn g (Set.Icc p s) :=
    c.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)).neg).continuousOn
  have gd (x : ℝ) (hx : x ∈ interior (Set.Icc p s)) :
      DifferentiableAt ℝ g x ∧ 0 ≤ deriv g x := by
    rw [interior_Icc] at hx
    obtain ⟨d,hf,lo⟩ := h x hx
    have e := hf.mul (((((hasDerivAt_id' x).sub_const p).const_mul K).neg).exp)
    refine ⟨e.differentiableAt,?_⟩
    have w : deriv g x = d*exp (-(K*(x-p))) + F x * (exp (-(K*(x-p))) * -(K*1)) := e.deriv
    rw [w]
    linarith [mul_le_mul_of_nonneg_right lo (exp_pos (-(K*(x-p)))).le]
  have m := monotoneOn_of_deriv_nonneg (convex_Icc p s) gc
    (fun x hx => (gd x hx).1.differentiableWithinAt) (fun x hx => (gd x hx).2)
  have z := m (Set.left_mem_Icc.mpr lt.le) (Set.right_mem_Icc.mpr lt.le) lt.le
  simp only [g,sub_self,mul_zero,neg_zero,exp_zero,mul_one] at z
  exact z.trans (mul_le_of_le_one_left (exp_pos _).le endpt)
#print axioms expBound
end
end Ant.Site
