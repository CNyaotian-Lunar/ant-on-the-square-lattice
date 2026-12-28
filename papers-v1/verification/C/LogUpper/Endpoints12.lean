import CriticalRate
open Axis AntTrial AntCycle AntAbe AntBK Filter Topology Real AntW AntPair
noncomputable section
namespace Press
variable {N R : ℕ} {p : ℝ}
lemma closed_budget (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioc 0 pc) :
    wt N p * condBig R p ≤ 256*((R:ℝ)+1)^4 * scale N R := by
  rcases hp.2.eq_or_lt with h|h
  · subst p
    have hc : ContinuousAt (fun p => wt N p * condBig R p) pc := by
      apply ContinuousAt.mul
      · exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id pc_strict_pos.ne').pow _
      apply ContinuousAt.div _ continuousAt_id pc_strict_pos.ne'
      apply Continuous.continuousAt
      unfold avg AntCycle.mass
      apply continuous_finset_sum
      intro x _
      apply Continuous.mul _ continuous_const
      apply continuous_finset_prod
      intro i _
      cases e : x i <;> simp [bit] <;> fun_prop
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Iio pc))
    filter_upwards [Ioo_mem_nhdsLT pc_strict_pos] with p hp'
    exact big_budget hn hr hp'
  exact big_budget hn hr ⟨hp.1,h⟩
theorem regular_closed (hn : 1 ≤ N) (hr : N ≤ R) (hp : p ∈ Set.Ioc 0 pc)
    (v : Col N R → ℝ) (hv : AntCut.mass v N ≤
        (R:ℝ)^2 * (exp 1 * wt N p) * condBig R p) :
    AntCut.mass v N ≤ (256*exp 1)*((R:ℝ)+1)^6 * scale N R := by
  have h := closed_budget hn hr hp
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

lemma initial (hn : 1 ≤ N) (hr : N ≤ R) (v : Col N R → ℝ)
    (hv : AntCut.mass v N ≤ (R:ℝ)^2 * wt N pc) :
    AntCut.mass v N ≤ (256*exp 1)*((R:ℝ)+1)^6 * scale N R := by
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left (pc_budget hn hr) (sq_nonneg _)).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have ht := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R)
    (show (R:ℝ) ≤ (R:ℝ)+1 by linarith) 2
  apply (ht.trans (pow_le_pow_right₀ (show (1:ℝ) ≤ R+1 by simp)
    (show 2 ≤ 6 by decide))).trans
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.add_one_le_exp 1])
#print axioms regular_closed
#print axioms initial
end Press
