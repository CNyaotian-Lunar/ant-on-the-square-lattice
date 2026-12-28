import LogLower
open Axis Real AntAbe
noncomputable section
namespace Press
variable {N R : ℕ} {p : ℝ}
def scale (N R : ℕ) := exp (N * P ((R:ℝ)/N))
def wt (N : ℕ) (p : ℝ) := ((1-p)/p)^N
theorem power_budget (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc) :
    wt N p * exp (-(R:ℝ)*Axis.inverse p) ≤ scale N R := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht : 1 ≤ (R:ℝ)/N := (one_le_div hn').mpr (by exact_mod_cast hr)
  have hb := mul_le_mul_of_nonneg_right (leP hp ht) hn'.le
  rw [obj, sub_mul, mul_right_comm ((R:ℝ)/N),div_mul_cancel₀ _ hn'.ne'] at hb
  have he : wt N p = exp (N*b p) := by
    rw [wt,b,exp_nat_mul,exp_log (div_pos (sub_pos.mpr (inside hp)) hp.1)]
  rw [he,← exp_add,scale,exp_le_exp]
  linarith
def cut (R : ℕ) : ℝ := 1/(16*((R:ℝ)+1)^2)
lemma cut_mem (hr : 1 ≤ R) : cut R ∈ Set.Ioo 0 pc := by
  have h : (1:ℝ) ≤ R := by exact_mod_cast hr
  refine ⟨by unfold cut; positivity,lt_trans ?_ sample.2⟩
  apply one_div_lt_one_div_of_lt (by norm_num)
  nlinarith

lemma cut_mass (hr : 1 ≤ R) {m : ℕ} (hm : (m:ℝ) ≤ 8*((R:ℝ)+1)^2) :
    1/2 ≤ (1-cut R)^m := by
  have hu := inside (cut_mem hr)
  rw [sub_eq_add_neg]
  apply le_trans _ (one_add_mul_le_pow (show -2 ≤ -cut R by linarith) m)
  have he : (m:ℝ)*cut R ≤ 1/2 := by
    rw [cut,mul_one_div,div_le_iff₀ (by positivity)]
    linarith
  linarith

lemma small_weight (hn : 1 ≤ N) (hr : N ≤ R) (hp : 0 < p) (hs : p ≤ cut R)
    {m : ℕ} (hm : ((m+N:ℕ):ℝ) ≤ 8*((R:ℝ)+1)^2) :
    wt N p * (p/cut R)^R ≤ 2*wt N (cut R)*(1-cut R)^m := by
  have hc := (cut_mem (hn.trans hr)).1
  have hu := inside (cut_mem (hn.trans hr))
  have hw : 0 ≤ wt N p := pow_nonneg (div_nonneg (by linarith) hp.le) _
  have ht := cut_mass (hn.trans hr) hm
  rw [pow_add] at ht
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (div_nonneg hp.le hc.le) ((div_le_one hc).mpr hs) hr) hw)
  rw [wt,← mul_pow,show (1-p)/p*(p/cut R) = (1-p)/cut R by field_simp,
    wt,div_pow,div_pow]
  have hb : (1-p)^N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hd : 0 < cut R ^ N := pow_pos hc _
  field_simp
  linarith

theorem large_weight (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioo 0 pc)
    (hs : cut R ≤ p) {C y : ℝ} (hc : 0 ≤ C)
    (hy : y ≤ C*((R:ℝ)+1)^4 / p * exp (-(R:ℝ)*Axis.inverse p)) :
    wt N p * y ≤ 16*C*((R:ℝ)+1)^6 * scale N R := by
  have hw : 0 ≤ wt N p := pow_nonneg (div_pos (sub_pos.mpr (inside hp)) hp.1).le _
  have ht : 1 / p ≤ 16*((R:ℝ)+1)^2 := by
    rw [cut,div_le_iff₀ (by positivity)] at hs
    rw [div_le_iff₀ hp.1,mul_comm]
    exact hs
  calc
    _ ≤ wt N p * (C*((R:ℝ)+1)^4 / p * exp (-(R:ℝ)*Axis.inverse p)) :=
      mul_le_mul_of_nonneg_left hy hw
    _ = C*((R:ℝ)+1)^4*(1/p)*(wt N p * exp (-(R:ℝ)*Axis.inverse p)) := by ring
    _ ≤ C*((R:ℝ)+1)^4*(16*((R:ℝ)+1)^2)*scale N R :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) (power_budget hn hr hp)
        (mul_nonneg hw (exp_pos _).le) (by positivity)
    _ = _ := by ring
end Press
