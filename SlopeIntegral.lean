import SlopeBound
import LogDer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Ant.Kaluza
open Finset MeasureTheory
noncomputable section

def term (r : ℕ → ℚ) (n : ℕ) := logD r (n+1) / ((n:ℝ)+1)

theorem contSlope (r : ℕ → ℚ) (n : ℕ) : Continuous (slope r n) :=
  continuous_finset_sum _ fun k _ => (continuous_id.pow k).mul continuous_const

theorem intSlope (r : ℕ → ℚ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, slope r n t) = term r n := by
  unfold slope term logD
  rw [intervalIntegral.integral_finset_sum (f := fun k (t : ℝ) =>
    t^k * (powerCoeff r (k+1) (n+1) : ℝ)) (fun k _ =>
    ((continuous_id.pow k).mul continuous_const).intervalIntegrable _ _), sum_div]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_mul_const,integral_pow]
  simp only [pw,Nat.cast_add,Nat.cast_one,one_pow,zero_pow (Nat.succ_ne_zero i),sub_zero]
  field_simp

theorem logBoundInt (m : ℝ) (hm : 0 < m) :
    (∫ t in (0:ℝ)..1, (1-m)/(1-t+t*m)) = -Real.log m := by
  have h := intervalIntegral.smul_integral_comp_mul_add
    (f := fun x : ℝ => x⁻¹) (a := 0) (b := 1) (m-1) 1
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel,smul_eq_mul,
    integral_inv_of_pos zero_lt_one hm,div_one] at h
  rw [← h, ← neg_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [show 1-t+t*m = (m-1)*t+1 by ring,div_eq_mul_inv,neg_sub]

#print axioms intSlope
#print axioms logBoundInt
end
end Ant.Kaluza
