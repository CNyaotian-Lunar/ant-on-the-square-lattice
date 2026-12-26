import Sprinkle
namespace Ant.Site
open Real
noncomputable section
theorem halfRate (x t N : ℝ) (hx : 0 < x) (large : 2 ≤ t*N) :
    exp (-(t*N)) ≤ 1/2 * x^(t*x/2*N) := by
  have e := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at e
  have s := mul_le_mul_of_nonneg_right e hx.le
  rw [sub_mul,inv_mul_cancel₀ hx.ne'] at s
  have b : -1 ≤ log x * x := by linarith
  have l : 0 < t*N := by linarith
  rw [rpow_def_of_pos hx]
  have c : -(t*N) ≤ -1 + log x * (t*x/2*N) := by
    linarith [mul_le_mul_of_nonneg_right b l.le]
  apply (exp_le_exp.mpr c).trans
  rw [exp_add,exp_neg]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])

def MissRate := ∃ B a : ℝ, 0 < B ∧ 0 ≤ a ∧
  ∀ r : unitInterval, pc < r.val → r.val < 1 → ∀ M : ℕ, ∃ N ≥ M,
    law.real (miss r N) ≤ exp (-(B * (r.val-pc)^a * N))

theorem thinHalf (p q : unitInterval) (N : ℕ) (hq : q.val < 1)
    (δ : ℝ) (h : law.real (miss (p*q) N) ≤ 1/2 * (1-q.val)^(δ*N)) :
    1/2 ≤ law.real (strongBox p N δ) := by
  have l := (thinLoss p q N δ hq).trans h
  have e := le_of_mul_le_mul_right l (rpow_pos_of_pos (sub_pos.mpr hq) _)
  linarith
#print axioms halfRate
#print axioms thinHalf
end
end Ant.Site
