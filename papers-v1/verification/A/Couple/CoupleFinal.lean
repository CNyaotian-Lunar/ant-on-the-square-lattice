import CoupleArm
open AntCycle AntTrial Classical Finset Axis Real
noncomputable section
namespace Fuse
variable (q : Param) (R : ℕ)
theorem exact_loss : exp (-(R:ℝ)*zeta q) ≤
    8*((R:ℝ)+2)*(8*((R:ℝ)+1)*(((offsets (R+1)).card:ℝ)*(loss (R+1)*H q R))) := by
  obtain ⟨f,hf⟩ := (attained q R).1
  have h := lower q (R+2) (by omega)
  unfold Axis.cost at h
  rw [show R+2-1=R+1 by omega] at h
  push_cast at h
  have e := arm_cost q f
  unfold K at e
  rw [hf] at e
  have g := h.trans (mul_le_mul_of_nonneg_left e (by positivity))
  have t := p_exp q 2
  push_cast at t
  apply le_of_mul_le_mul_left _ (pow_pos q.hp 2)
  apply (mul_le_mul_of_nonneg_right t (exp_pos _).le).trans
  rw [←exp_add, show -(2:ℝ)*zeta q + -(R:ℝ)*zeta q = -((R:ℝ)+2)*zeta q by ring]
  exact g.trans_eq (by ring)
theorem polynomial : exp (-(R:ℝ)*zeta q) ≤ 131072*((R:ℝ)+2)^11*H q R := by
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
    _ ≤ 8*w*(8*w*(c*((2*c)^2*(2*c*w)*H q R))) := by
      unfold c w
      rw [show (R:ℝ)+1+1=(R:ℝ)+2 by ring]
      gcongr; linarith
    _ = _ := by unfold c w; ring
end Fuse
#print axioms Fuse.polynomial


namespace Fuse
theorem H_log (q : Param) (R : ℕ) :
    |log (H q R)+(R:ℝ)*zeta q| ≤ 28*log ((R:ℝ)+2) := by
  let w := (R:ℝ)+2
  have hw : 2 ≤ w := by unfold w; simp
  have wp : 0 < w := by linarith
  have hp := H_pos q R
  have a : exp (-(R:ℝ)*zeta q) ≤ w^28 * H q R := by
    apply (polynomial q R).trans
    rw [show w^28 = w^17*w^11 by ring]
    have t : (131072:ℝ) ≤ w^17 := by
      rw [show (131072:ℝ)=2^17 by norm_num]
      gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t (pow_nonneg wp.le 11)) hp.le
  have b : H q R ≤ w^28 * exp (-(R:ℝ)*zeta q) := by
    apply (H_upper q R).trans
    rw [show w^28 = w^23*w^5 by ring]
    have t : (8192:ℝ) ≤ w^23 := by
      apply le_trans (b := (2:ℝ)^23) (by norm_num)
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
end Fuse
#check Fuse.H_log
#print axioms Fuse.H_log
