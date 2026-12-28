import WindowWeight
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset Real
noncomputable section
namespace Axis
variable (q : Param) (L : ℝ) (hL : 1 ≤ L) (hc : q.p*(L+3) < 1)
include hL hc
theorem weightedAbs (x : Plane) : T q 0 x * L^x.1.natAbs ≤ q.p := by
  have hl : 0 ≤ L := by linarith
  by_cases e : 0 ≤ x.1
  · simpa [show x.1.toNat = x.1.natAbs by omega] using weightedT q x L hL hc
  have t := T_map q 0 x (fun z => -z) neg_injective
    (by simp only [Near,Prod.fst_neg,Prod.snd_neg]; intros; omega)
  dsimp only at t
  rw [neg_zero] at t
  apply (mul_le_mul_of_nonneg_right t (pow_nonneg hl _)).trans
  rw [show x.1.natAbs = (-x).1.toNat by rw [Prod.fst_neg]; omega]
  exact weightedT q _ L hL hc
theorem weightedSpan (x : Plane) : T q 0 x * L^(spanBox x) ≤ q.p := by
  by_cases e : x.2.natAbs ≤ x.1.natAbs
  · rw [spanBox,max_eq_left e]
    exact weightedAbs q L hL hc x
  have g := T_map q 0 x Prod.swap Prod.swap_injective
    (by simp only [Near,Prod.fst_swap,Prod.snd_swap]; tauto)
  rw [spanBox,max_eq_right (le_of_not_ge e)]
  exact (mul_le_mul_of_nonneg_right g (pow_nonneg (by linarith : 0 ≤ L) _)).trans
    (weightedAbs q L hL hc x.swap)
theorem arm_weight (r : ℕ) (hr : 0 < r) : arm q r * L^r ≤ 8*(r:ℝ)*q.p := by
  have hl : 0 ≤ L^r := pow_nonneg (by linarith) r
  have h : arm q r ≤ ∑ i ∈ rim r, F q (offsets r) 0 i := by
    apply unionLe q (offsets r) (rim r) _ (access (offsets r) 0)
    rintro w ⟨z,hz,g⟩
    exact ⟨z,(memR hr).mpr (by simpa using hz),g⟩
  apply (mul_le_mul_of_nonneg_right h hl).trans
  rw [sum_mul]
  have e : ∑ _i ∈ rim r, q.p = 8*(r:ℝ)*q.p := by
    rw [sum_const,nsmul_eq_mul,cardR hr]; push_cast; rfl
  apply le_trans _ e.le
  apply sum_le_sum
  intro i hi
  apply (mul_le_mul_of_nonneg_right (F_le q _ _ _) hl).trans
  simpa only [(memR hr).mp hi] using weightedSpan q L hL hc i
omit hL hc in
theorem marked (h : q.p < 1/4) : log ((1-4*q.p)/q.p) ≤ zeta q := by
  have hp := q.hp
  let M := (1-4*q.p)/q.p
  have hM : 0 < M := div_pos (by linarith) hp
  by_cases t : 1 ≤ M
  · have g : q.p*(M+3) < 1 := by
      unfold M; field_simp; linarith
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    have e := weightedSpan q M t g (pt (k+1))
    rw [span_pt] at e
    change tau q (k+1) * M^(k+1) ≤ q.p at e
    have v := log_nonpos (mul_pos (tau_pos q _) (pow_pos hM _)).le (e.trans q.hu.le)
    rw [log_mul (tau_pos q _).ne' (pow_pos hM _).ne',log_pow] at v
    unfold rate
    rw [le_div_iff₀ (by positivity)]
    change log M * _ ≤ _
    linarith
  · exact (log_nonpos hM.le (le_of_not_ge t)).trans (zeta_nn q)
end Axis
#print axioms Axis.arm_weight
#print axioms Axis.marked
#check one_add_mul_le_pow
