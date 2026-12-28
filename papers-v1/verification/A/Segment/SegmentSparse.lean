import SegmentLower
open Real
noncomputable section
namespace Axis
variable (q : Param) (R : ℕ)
theorem H_pos : 0 < H q R := by
  have hp := q.hp
  exact lt_of_lt_of_le (by positivity) (H_lower q R)
theorem small_zeta (h : q.p ≤ 1/8) : -log q.p - 8*q.p ≤ zeta q := by
  have hp := q.hp
  have h0 : 0 < 1-4*q.p := by linarith
  have g := marked q (by linarith)
  rw [log_div h0.ne' hp.ne'] at g
  have t := log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [log_inv] at t
  have e : (1-4*q.p)⁻¹ ≤ 8*q.p + 1 := by
    rw [inv_le_iff_one_le_mul₀ h0]
    nlinarith
  linarith
theorem small_exp (h : q.p ≤ 1/8) (hr : 4*(R:ℝ)*q.p ≤ 1) :
    exp (-(R:ℝ)*zeta q - 2) ≤ q.p^R := by
  rw [← le_log_iff_exp_le (pow_pos q.hp _),log_pow]
  linarith [mul_le_mul_of_nonneg_left (small_zeta q h) (show 0 ≤ (R:ℝ) by positivity)]
theorem H_sparse (hr : 2 ≤ R) (h : q.p ≤ 1/(4*(R:ℝ))) :
    exp (-(R:ℝ)*zeta q - 2) / (4*((R:ℝ)+1)^2) ≤ H q R := by
  have hp := q.hp
  have e := (le_div_iff₀ (by positivity : 0 < 4*(R:ℝ))).mp h
  have t : (2:ℝ) ≤ R := by exact_mod_cast hr
  apply le_trans _ (H_lower q R)
  exact div_le_div_of_nonneg_right (small_exp q R (by nlinarith) (by linarith)) (by positivity)
theorem H_unit : exp (-zeta q - 2) / 128 ≤ H q 1 := by
  have t := H_lower q 1
  norm_num at t
  by_cases h : q.p ≤ 1/8
  · have g := small_exp q 1 h (by norm_num; linarith)
    norm_num at g
    linarith [q.hp]
  · have e := exp_le_one_iff.mpr (show -zeta q - 2 ≤ 0 by linarith [zeta_nn q])
    linarith
theorem two_sided :
    q.p^R / (4*((R:ℝ)+1)^2) ≤ H q R ∧
    H q R ≤ 8192*((R:ℝ)+1)^5*exp (-(R:ℝ)*zeta q) := ⟨H_lower q R,H_upper q R⟩
end Axis
#print axioms Axis.H_sparse
#print axioms Axis.H_unit
#print axioms Axis.two_sided
#check Axis.H_sparse
#check Axis.H_unit
#check Axis.two_sided
