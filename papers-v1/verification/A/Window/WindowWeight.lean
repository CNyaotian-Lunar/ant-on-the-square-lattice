import WindowFirst
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset Real
noncomputable section
namespace Axis
def gap (a b : Plane) := (b.1-a.1).toNat
theorem weighted (q : Param) (S : Finset Plane) (a b : Plane)
    (L : ℝ) (hL : 1 ≤ L) (hc : q.p*(L+3) < 1) : F q S a b * L^(gap a b) ≤ q.p := by
  by_contra! h
  have hp := q.hp
  have ha : a ∈ S := by
    by_contra t
    rw [absent q S a b t,zero_mul] at h
    linarith
  let val := fun x => F q S x b * L^(gap x b)
  obtain ⟨x,hx,hmax⟩ := exists_max_image S val ⟨a,ha⟩
  have t := h.trans_le (hmax a ha)
  have tp : 0 < val x := hp.trans t
  have maxall (y : Plane) : F q S y b * L^(gap y b) ≤ val x := by
    by_cases e : y ∈ S
    · exact hmax y e
    · rw [absent q S y b e,zero_mul]; exact tp.le
  have ne : x ≠ b := by
    rintro rfl
    have he : val x = F q S x x := by simp [val,gap]
    exact t.not_ge (he.le.trans (start_le q S x x))
  have hnn (y : Plane) : 0 ≤ F q S y b := by rw [F_eq]; exact measureReal_nonneg
  have h₁ (y : Plane) (hy : gap x b ≤ gap y b + 1) :
      F q S y b * L^(gap x b) ≤ val x * L := by
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hy) (hnn y))
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (maxall y) (by linarith)
  have h₂ (y : Plane) (hy : gap x b ≤ gap y b) :
      F q S y b * L^(gap x b) ≤ val x :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hy) (hnn y)).trans (maxall y)
  have hsum : (∑ j, F q S (x+jumps j) b) * L^(gap x b) ≤ val x * (L+3) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,add_mul]
    apply le_trans (add_le_add (add_le_add (h₁ _ ?_) (h₂ _ ?_)) (add_le_add (h₂ _ ?_) (h₂ _ ?_)))
    · exact le_of_eq (by ring)
    all_goals simp only [gap,jumps,Prod.fst_add]; omega
  have hv : val x ≤ q.p * (val x * (L+3)) := by
    have e := mul_le_mul_of_nonneg_right (first q S x b ne)
      (pow_nonneg (show 0 ≤ L by linarith) (gap x b))
    rw [mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_left hsum hp.le)
  linarith [mul_lt_mul_of_pos_left hc tp]
theorem weightedT (q : Param) (b : Plane)
    (L : ℝ) (hL : 1 ≤ L) (hc : q.p*(L+3) < 1) :
    T q 0 b * L^b.1.toNat ≤ q.p := by
  apply le_of_tendsto' ((F_lim q 0 b).mul_const _)
  intro n
  simpa [gap] using weighted q (offsets n) 0 b L hL hc
end Axis
#print axioms Axis.weightedT
