import AxialFinite
open AntCycle AntTrial AntAbe Filter Classical Finset Real
open scoped Topology
noncomputable section
namespace Axis
theorem zeta_log (q : Param) : zeta q ≤ -log q.p := by
  by_contra! h
  have hd : 0 < zeta q + log q.p := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (-log q.p / (zeta q + log q.p))
  have hn' : 0 < n := by
    have g := lt_of_le_of_lt (div_nonneg (neg_nonneg.mpr (Real.log_nonpos q.hp.le q.hu.le)) hd.le) hn
    exact_mod_cast g
  have e := Real.log_le_log (pow_pos q.hp (n+1)) ((tau_lb q n).trans (tau_exp q n hn'))
  rw [log_pow,log_exp] at e
  push_cast at e
  linarith [(div_lt_iff₀ hd).mp hn]
def estimate (p : ℝ) (m : ℕ) := -log (8*(m:ℝ)*avg p (hit (ray (offsets (m-1)) 0 (m-1)))) / (m:ℝ)
theorem est_le (q : Param) (m : ℕ) (hm : 0 < m) : estimate q.p m ≤ zeta q := by
  have h := Real.log_le_log (exp_pos _) (lower q m hm)
  rw [log_exp] at h
  change -log (cost q m) / (m:ℝ) ≤ zeta q
  rw [div_le_iff₀ (by positivity)]
  linarith
theorem est_gap (q : Param) (m : ℕ) (hm : 2 ≤ m) (d : ℝ) (hd : 0 < d) :
    (zeta q - estimate q.p m)*(m:ℝ) ≤ log 64 + 2*(d*m-log d) - log q.p := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm0 : 0 < (m:ℝ) := by linarith
  have g := finite_arm q m hm
  have t := Real.log_le_log ((exp_pos _).trans_le g.1) g.2
  have hu : 0 < (m:ℝ)-1 := by linarith
  rw [log_mul (show 64*(m:ℝ)*(m-1) ≠ 0 by positivity) (exp_pos _).ne',log_exp,log_mul (show 64*(m:ℝ) ≠ 0 by positivity) hu.ne',
      log_mul (show (64:ℝ) ≠ 0 by norm_num) hm0.ne'] at t
  have e := Real.log_le_sub_one_of_pos (mul_pos hd hm0)
  rw [log_mul hd.ne' hm0.ne'] at e
  change (zeta q - -log (8*(m:ℝ)*arm q (m-1))/(m:ℝ)) * (m:ℝ) ≤ _
  rw [sub_mul,div_mul_cancel₀ _ hm0.ne']
  linarith [zeta_log q, Real.log_le_log hu (show (m:ℝ)-1 ≤ m by linarith)]
theorem uniform (a : ℝ) (ha : 0 < a) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ q : Param, a ≤ q.p → |estimate q.p m - zeta q| < ε := by
  let d := ε/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((log 64 - 2*log d - log a)/(ε/2))
  filter_upwards [eventually_ge_atTop (max n 2)] with m hm
  intro q hq
  have hm' : 2 ≤ m := by omega
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    (hn.trans_le (show (n:ℝ) ≤ m by exact_mod_cast (show n ≤ m by omega)))
  rw [abs_of_nonpos (sub_nonpos.mpr (est_le q m (by omega)))]
  apply lt_of_mul_lt_mul_right _ hm0.le
  have g := est_gap q m hm' d hd
  unfold d at h g
  linarith [Real.log_le_log ha hq]
end Axis
#print axioms Axis.uniform

