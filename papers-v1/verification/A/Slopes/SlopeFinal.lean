import SlopeFour
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace Slopes
variable (q : Param) (R : ℕ)
theorem exact_loss : exp (-(R:ℝ)*zeta q) ≤
    8*((R:ℝ)+2)*(4*((4*((R:ℝ)+1)+1)*(loss (R+1)*H q R))) := by
  obtain ⟨f,hf⟩ := (attained q R).1
  have h := lower q (R+2) (by omega)
  unfold Axis.cost at h
  rw [show R+2-1=R+1 by omega] at h
  push_cast at h
  have e := (arm_four q (R+1)).trans (mul_le_mul_of_nonneg_left (right_bound q f) (by norm_num))

  rw [hf] at e
  have g := h.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have t := p_exp q 2
  push_cast at t
  apply le_of_mul_le_mul_left _ (pow_pos q.hp 2)
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans
  rw [←exp_add, show -(2:ℝ)*zeta q + -(R:ℝ)*zeta q = -((R:ℝ)+2)*zeta q by ring]
  exact g.trans_eq (by ring)
theorem polynomial : exp (-(R:ℝ)*zeta q) ≤ 65536*((R:ℝ)+2)^9*H q R := by
  have hc (n : ℕ) : (offsets n).card = (2*n+1)*(2*n+1) := by
    simp only [offsets,card_product,Int.card_Icc]
    congr 1 <;> omega
  have h : ((offsets (R+1)).card:ℝ)+1 ≤ 4*((R:ℝ)+2)^2 := by
    rw [hc]; push_cast; nlinarith [show 0≤(R:ℝ) by positivity]
  have hh := H_pos q R
  have h' : ((offsets (R+1)).card:ℝ) ≤ 4*((R:ℝ)+2)^2 := by linarith
  apply (exact_loss q R).trans
  unfold loss
  push_cast
  let w : ℝ := (R:ℝ)+2
  let c := 4*w^2
  calc
    _ ≤ 8*w*(4*(4*w*((2*c)^2*(2*c*w)*H q R))) := by
      unfold c w
      rw [show (R:ℝ)+1+1=(R:ℝ)+2 by ring]
      gcongr; linarith
    _ = _ := by unfold c w; ring
end Slopes
#print axioms Slopes.polynomial


namespace Slopes
theorem H_log (q : Param) (R : ℕ) :
    |log (H q R)+(R:ℝ)*zeta q| ≤ 25*log ((R:ℝ)+2) := by
  let w := (R:ℝ)+2
  have hw : 2 ≤ w := by unfold w; simp
  have wp : 0 < w := by linarith
  have hp := H_pos q R
  have a : exp (-(R:ℝ)*zeta q) ≤ w^25 * H q R := by
    apply (polynomial q R).trans
    rw [show w^25 = w^16*w^9 by ring]
    have t : (65536:ℝ) ≤ w^16 := by
      rw [show (65536:ℝ)=2^16 by norm_num]
      gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (pow_nonneg wp.le 9)) hp.le
  have b : H q R ≤ w^25 * exp (-(R:ℝ)*zeta q) := by
    apply (H_upper q R).trans
    rw [show w^25 = w^20*w^5 by ring]
    have t : (8192:ℝ) ≤ w^20 := by
      apply le_trans (b := (2:ℝ)^20) (by norm_num)
      gcongr
    have u : (R:ℝ)+1 ≤ w := by unfold w; linarith
    gcongr
  have l := log_le_log (exp_pos _) a
  have u := log_le_log hp b
  rw [log_exp,log_mul (by positivity) hp.ne',log_pow] at l
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at u
  norm_num at l u
  unfold w at l u
  rw [abs_le]
  constructor <;> linarith only [l,u]
end Slopes
#check Slopes.H_log
#print axioms Slopes.H_log


