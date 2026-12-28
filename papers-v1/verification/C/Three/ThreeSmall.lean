import ThreeAxis
open Axis Real
noncomputable section
namespace Three
theorem explicit_lb (q : Param) (hs : q.p ≤ 1/24) :
    q.p * (1+4*q.p/3-6*q.p^2) ≤ exp (-zeta q) := by
  let t := 4*q.p/3-6*q.p^2
  have hp := q.hp
  have ht : 0 ≤ t := by unfold t; nlinarith
  have h1 : t ≤ 4*q.p/3 := by unfold t; nlinarith
  have h2 := mul_self_le_mul_self ht h1
  have h3 : t^3 ≤ t^2 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-t by linarith)]
  have h4 : (1+t)^3 ≤ 1+4*q.p-10*q.p^2 := by
    nlinarith only [h2,h3,show t=4*q.p/3-6*q.p^2 from rfl,sq_nonneg q.p]
  have h5 : (q.p*(1+t))^3 ≤ exp (-zeta q)^3 := by
    rw [mul_pow,← exp_nat_mul,show (↑(3:ℕ):ℝ)* -zeta q = -3*zeta q by norm_num]
    exact le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) (by linarith [paper q])
  rw [show 1+4*q.p/3-6*q.p^2=1+t by unfold t; ring]
  exact le_of_not_gt (fun h => (pow_lt_pow_left₀ h (exp_pos _).le (by decide : (3:ℕ) ≠ 0)).not_ge h5)

theorem strict (q : Param) (hs : q.p ≤ 1/24) :
    zeta q < log ((1-q.p)/q.p) := by
  have hp := q.hp
  have hq := sub_pos.mpr q.hu
  have h : q.p/(1-q.p) < exp (-zeta q) := by
    apply lt_of_lt_of_le _ (explicit_lb q hs)
    rw [div_lt_iff₀ hq]
    have h1 := mul_pos (pow_pos hp 2) (show 0 < 1-22*q.p+18*q.p^2 by
      nlinarith [mul_nonneg hp.le (show 0 ≤ 1/24-q.p by linarith)])
    linarith
  rw [← inv_div,Real.log_inv]
  linarith [(Real.log_lt_iff_lt_exp (by positivity)).mpr h]
end Three
#print axioms Three.strict
