import AxialCont
open Filter Classical Real
open scoped Topology
noncomputable section
namespace Axis
theorem rate_limit (q : Param) : Tendsto (rate q) atTop (𝓝 (zeta q)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact ha.trans_le (zeta_le q n hn)
  intro b hb
  obtain ⟨m,hm,h⟩ : ∃ m : ℕ, 0 < m ∧ rate q m < b := by
    by_contra! h
    apply hb.not_ge
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    exact h _ (by omega)
  have hd : 0 < b-rate q m := by linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((m:ℝ)*(-log q.p)/(b-rate q m))
  filter_upwards [eventually_ge_atTop (max m j)] with n hn
  let k := n/m
  let r := n%m
  have hk : 0 < k := Nat.div_pos (by omega) hm
  have hr : r < m := Nat.mod_lt _ hm
  have eq : k*m+r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n m
  have hg := Real.log_le_log (mul_pos (pow_pos (tau_pos q m) k) (pow_pos q.hp (r+1)))
    ((mul_le_mul (powers q k m hk) (tau_lb q r) (pow_pos q.hp _).le
      (tau_pos q _).le).trans (tau_mul q _ _))
  rw [eq,log_mul (pow_pos (tau_pos q m) k).ne' (pow_pos q.hp (r+1)).ne',log_pow,log_pow] at hg
  have hm0 : 0 < (m:ℝ) := by positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have g := (div_lt_iff₀ hd).mp (hj.trans_le (show (j:ℝ) ≤ n by exact_mod_cast (show j ≤ n by omega)))
  have g₁ := mul_le_mul_of_nonneg_right (show ((r+1:ℕ):ℝ) ≤ m by exact_mod_cast hr)
    (neg_nonneg.mpr (log_nonpos q.hp.le q.hu.le))
  have g₂ := mul_le_mul_of_nonneg_right (show (k:ℝ)*m ≤ n by exact_mod_cast (show k*m ≤ n by omega))
    (rate_nn q m)
  rw [mul_assoc,show (m:ℝ)*rate q m = -log (tau q m) by
    unfold rate; rw [mul_div_cancel₀ _ hm0.ne']] at g₂
  change -log (tau q n)/(n:ℝ) < b
  rw [div_lt_iff₀ hn0]
  linarith only [hg,g,g₁,g₂]
end Axis
#print axioms Axis.rate_limit
#check Axis.uniform
#check Axis.cont
#check Axis.rate_limit
