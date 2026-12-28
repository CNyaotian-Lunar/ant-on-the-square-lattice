import SquareGroup
open AntCycle AntTrial Classical Finset Axis Real Fuse Slopes
noncomputable section
namespace SqPath
variable (q : Param) (R : ℕ)
theorem exact_factor : exp (-(R:ℝ)*zeta q) ≤
    8*((R:ℝ)+2)*(4*((4*((R:ℝ)+1)+1)*(factor (R+1)*H q R))) := by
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
theorem polynomial : exp (-(R:ℝ)*zeta q) ≤ 8192*((R:ℝ)+2)^5*H q R := by
  have hc (n : ℕ) : (offsets n).card = (2*n+1)*(2*n+1) := by
    simp only [offsets,card_product,Int.card_Icc]
    congr 1 <;> omega
  have h : ((offsets (R+1)).card:ℝ)+1 ≤ 4*((R:ℝ)+2)^2 := by
    rw [hc]; push_cast; nlinarith [show 0≤(R:ℝ) by positivity]
  have hh := H_pos q R
  have h' : ((offsets (R+1)).card:ℝ) ≤ 4*((R:ℝ)+2)^2 := by linarith
  apply (exact_factor q R).trans
  unfold factor
  push_cast
  let w : ℝ := (R:ℝ)+2
  let c := 4*w^2
  calc
    _ ≤ 8*w*(4*(4*w*(16*c*w*H q R))) := by
      unfold c w
      rw [show (R:ℝ)+1+1=(R:ℝ)+2 by ring]
      gcongr; linarith
    _ = _ := by unfold c w; ring
end SqPath
#print axioms SqPath.polynomial


namespace SqPath
theorem H_log (q : Param) (R : ℕ) :
    |log (H q R)+(R:ℝ)*zeta q| ≤ 18*log ((R:ℝ)+2) := by
  let w := (R:ℝ)+2
  have hw : 2 ≤ w := by unfold w; simp
  have wp : 0 < w := by linarith
  have hp := H_pos q R
  have a : exp (-(R:ℝ)*zeta q) ≤ w^18 * H q R := by
    apply (polynomial q R).trans
    rw [show w^18 = w^13*w^5 by ring]
    have t : (8192:ℝ) ≤ w^13 := by
      rw [show (8192:ℝ)=2^13 by norm_num]
      gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (pow_nonneg wp.le 5)) hp.le
  have b : H q R ≤ w^18 * exp (-(R:ℝ)*zeta q) := by
    apply (H_upper q R).trans
    rw [show w^18 = w^13*w^5 by ring]
    have t : (8192:ℝ) ≤ w^13 := by
      apply le_trans (b := (2:ℝ)^13) (by norm_num)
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
end SqPath
#check SqPath.H_log
#print axioms SqPath.H_log



