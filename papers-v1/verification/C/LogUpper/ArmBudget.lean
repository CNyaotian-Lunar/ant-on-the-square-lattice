import DiamArm
open Axis Real AntAbe AntW
noncomputable section
namespace Press
variable {N R : ℕ} {p : ℝ}
theorem big_bound (q : Param) (hr : 1 ≤ R) :
    condBig R q.p ≤ 256*((R:ℝ)+1)^4 * exp (-(R:ℝ)*zeta q) := by
  apply (union_arm q R).trans
  apply (mul_le_mul_of_nonneg_left (one_site_arm q hr) (sq_nonneg (2*(R:ℝ)+1))).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*(R:ℝ)+1 by positivity)
    (show 2*(R:ℝ)+1 ≤ 2*((R:ℝ)+1) by linarith) 2
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R)
    (show (R:ℝ) ≤ (R:ℝ)+1 by linarith) 2
  apply (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 64))
    (by positivity) (by positivity)).trans_eq
  ring

theorem big_budget (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc) :
    wt N p * condBig R p ≤ 256*((R:ℝ)+1)^4 * scale N R := by
  have hq : condBig R p ≤ 256*((R:ℝ)+1)^4 * exp (-(R:ℝ)*Axis.inverse p) := by
    rw [Axis.inverse,dif_pos ⟨hp.1,inside hp⟩]
    exact big_bound ⟨p,hp.1,inside hp⟩ (hn.trans hr)
  have hw : 0 ≤ wt N p := pow_nonneg (div_pos (sub_pos.mpr (inside hp)) hp.1).le _
  apply (mul_le_mul_of_nonneg_left hq hw).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (power_budget hn hr hp) (by positivity)

theorem regular (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc)
    (v : Col N R → ℝ) (hv : AntCut.mass v N ≤
        (R:ℝ)^2 * (exp 1 * wt N p) * condBig R p) :
    AntCut.mass v N ≤ (256*exp 1)*((R:ℝ)+1)^6 * scale N R := by
  have h := big_budget hn hr hp
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R)
    (show (R:ℝ) ≤ (R:ℝ)+1 by linarith) 2
  have hz : 0 ≤ 256*((R:ℝ)+1)^4 * scale N R :=
    mul_nonneg (by positivity) (exp_pos _).le
  apply hv.trans
  rw [mul_assoc,mul_assoc]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (exp_pos 1).le)
    (sq_nonneg (R:ℝ))).trans
  apply (mul_le_mul_of_nonneg_right ht (mul_nonneg (exp_pos _).le hz)).trans_eq
  generalize scale N R = t
  ring
#print axioms regular
end Press
