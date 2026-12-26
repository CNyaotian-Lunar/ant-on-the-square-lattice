import ArmMean
namespace Ant.Site
open Real
noncomputable section
theorem slowExp {η : ℝ} {N : ℕ} (hN : 0 < N) (e : 3 ≤ η * N)
    {x R : ℝ} (hx : 0 < x) (hr : 1 ≤ R) :
    exp (-(x * R^η)) ≤ ((N:ℝ)/x)^N / R^3 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < R := by linarith
  have b := rpow_le_rpow_of_exponent_le hr e
  rw [rpow_mul hp.le, rpow_natCast,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at b
  have t : x*R^η / N ≤ exp (x*R^η / N) := by
    linarith [add_one_le_exp (x*R^η / N)]
  have z := pow_le_pow_left₀ (by positivity) t N
  rw [← exp_nat_mul, mul_div_cancel₀ _ hn.ne',div_pow,mul_pow] at z
  rw [exp_neg,div_pow]
  field_simp
  exact (mul_le_mul_of_nonneg_left b (pow_nonneg hx.le N)).trans
    ((div_le_iff₀ (pow_pos hn N)).mp z)

theorem weighted {R : ℝ} (h : 1 ≤ R) :
    (1/R^3) * (2*(R-1)+1) ≤ 4 * (1/R - 1/(R+1)) := by
  have p : 0 < R := by linarith
  field_simp
  nlinarith [sq_nonneg (R-1)]

theorem cubicTotal {p D : ℝ} (hd : 0 ≤ D)
    (e : ∀ k : ℕ, law.real (arm p k) ≤ D * (1/((k:ℝ)+1)^3)) (n : ℕ) :
    tailCost p n ≤ D * 4 := by
  let f := fun k : ℕ => 1/((k:ℝ)+1)
  have b : (∑ k ∈ Finset.range n, (f k - f (k+1))) ≤ 1 := by
    rw [Finset.sum_range_sub']
    simp only [f,Nat.cast_zero,zero_add,div_one]
    exact sub_le_self _ (by positivity)
  apply le_trans _ (show D * 4 * (∑ k ∈ Finset.range n, (f k - f (k+1))) ≤ D * 4 from
    mul_le_of_le_one_right (by positivity) b)
  rw [tailCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply le_trans (mul_le_mul_of_nonneg_right (e k) (by positivity : 0 ≤ 2*(k:ℝ)+1))
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  simpa only [f,Nat.cast_succ,add_sub_cancel_right] using
    weighted (R := (k:ℝ)+1) (by simp)
#print axioms cubicTotal
#print axioms slowExp
end
end Ant.Site
