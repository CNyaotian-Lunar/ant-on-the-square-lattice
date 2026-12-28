import WalkMax
open Axis Real Filter
noncomputable section
namespace Walk
variable (q : Param) {s : ℝ}
theorem paper (hs : 0 < s) (hd : q.p*(s+s⁻¹+2) < 1) (n : ℕ) :
    tau q n ≤ q.p * (s^n)⁻¹ / (1-q.p*(s+s⁻¹+2)) := by
  have hp := q.hp
  apply le_trans _ (le_div_self (by positivity) (sub_pos.mpr hd) (by
    exact sub_le_self _ (by positivity)))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact axis_bound q hs hd n

theorem log_lower (hs : 0 < s) (hd : q.p*(s+s⁻¹+2) < 1) : log s ≤ zeta q := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  have hh := Real.log_le_log (mul_pos (tau_pos q (j+1)) (pow_pos hs _))
    ((axis_bound q hs hd (j+1)).trans q.hu.le)
  rw [Real.log_mul (tau_pos _ _).ne' (pow_pos hs _).ne',Real.log_pow,Real.log_one] at hh
  unfold rate
  rw [le_div_iff₀ (by positivity)]
  linarith
theorem small (hs : q.p ≤ 1/24) : log ((1-3*q.p)/q.p) ≤ zeta q := by
  have hp := q.hp
  have h1 : 1 < (1-3*q.p)/q.p := (lt_div_iff₀ hp).mpr (by linarith)
  have hu := zero_lt_one.trans h1
  apply log_lower q hu
  have hi : ((1-3*q.p)/q.p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
  nlinarith [mul_lt_mul_of_pos_left hi hp]
theorem upper (hs : q.p ≤ 1/24) : exp (-zeta q) ≤ q.p/(1-3*q.p) := by
  have hp := q.hp
  rw [← inv_div,exp_neg]
  have h : 0 < (1-3*q.p)/q.p := div_pos (by linarith) hp
  exact (inv_le_inv₀ (exp_pos _) h).mpr ((log_le_iff_le_exp h).mp (small q hs))
end Walk
