import WindowMarked
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset Real
noncomputable section
namespace Axis
variable (q : Param) (R : ℕ)
theorem tiny (h : 8*((R:ℝ)+1)*q.p ≤ 1) :
    arm q (R+1) ≤ 16*((R:ℝ)+1)*q.p^(R+2) := by
  have hp := q.hp
  have hr : 0 ≤ (R:ℝ)*q.p := by positivity
  have hu : q.p ≤ 1/8 := by linarith
  have hL : 1 ≤ (1-4*q.p)/q.p := (le_div_iff₀ hp).mpr (by linarith)
  have hc : q.p*((1-4*q.p)/q.p + 3) < 1 := by field_simp; linarith
  have e := arm_weight q _ hL hc (R+1) (by omega)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _)] at e
  have t := one_add_mul_le_pow (show -2 ≤ -4*q.p by linarith) (R+1)
  rw [show 1+ -4*q.p = 1-4*q.p by ring] at t
  push_cast at e t
  have s : (1:ℝ)/2 ≤ (1-4*q.p)^(R+1) := by linarith
  have g := (mul_le_mul_of_nonneg_left s (arm_nn q (R+1))).trans e
  rw [pow_succ q.p (R+1)]
  linarith
theorem p_exp : q.p^R ≤ exp (-(R:ℝ)*zeta q) := by
  rw [← log_le_iff_le_exp (pow_pos q.hp _),log_pow]
  linarith [mul_le_mul_of_nonneg_left (zeta_log q) (show 0 ≤ (R:ℝ) by positivity)]
theorem scaled_arm :
    arm q (R+1)/q.p^2 ≤ 512*((R:ℝ)+1)^3 * exp (-(R:ℝ)*zeta q) := by
  have hp := q.hp
  have ht : 1 ≤ (R:ℝ)+1 := by simp
  by_cases h : 8*((R:ℝ)+1)*q.p ≤ 1
  · apply (div_le_div_of_nonneg_right (tiny q R h) (sq_nonneg _)).trans
    rw [pow_add,← mul_assoc,mul_div_cancel_right₀ _ (pow_pos hp 2).ne']
    apply mul_le_mul _ (p_exp q R) (by positivity) (by positivity)
    have e := pow_le_pow_right₀ ht (show 1 ≤ 3 by omega)
    rw [pow_one] at e
    linarith
  · have g := upper q (R+1) (by omega)
    push_cast at g
    have e : exp (-((R:ℝ)+1)*zeta q) ≤ exp (-(R:ℝ)*zeta q) := by
      rw [exp_le_exp]; linarith [zeta_nn q]
    have u := g.trans (mul_le_mul_of_nonneg_left e (by positivity))
    rw [div_le_iff₀ (pow_pos hp _)]
    apply u.trans
    have t : 1 ≤ (8*((R:ℝ)+1)*q.p)^2 := one_le_pow₀ (le_of_not_ge h)
    apply le_trans (le_mul_of_one_le_right (by positivity) t)
    exact le_of_eq (by ring)
theorem H_upper : H q R ≤ 8192*((R:ℝ)+1)^5*exp (-(R:ℝ)*zeta q) := by
  apply (H_le q R).trans
  rw [mul_div_assoc]
  have e : factor R ≤ 16*((R:ℝ)+1)^2 := by unfold factor; nlinarith [show 0 ≤ (R:ℝ) by positivity]
  apply le_trans (mul_le_mul e (scaled_arm q R) (div_nonneg (arm_nn q _) (sq_nonneg _)) (by positivity))
  exact le_of_eq (by ring)
end Axis
#print axioms Axis.H_upper
#check Axis.H_upper
#print Axis.H
#print AntCycle.rho
#print AntCycle.conditional

