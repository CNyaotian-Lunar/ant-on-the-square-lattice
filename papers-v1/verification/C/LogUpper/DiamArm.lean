import WindowUpper
import GridTail
open Axis Real AntAbe AntCycle AntTrial AntBK Finset
noncomputable section
namespace Press
variable {N R : ℕ}
def big (R : ℕ) (x : Offset R → Bool) :=
  ∃ a ∈ offsets R, access (offsets R) 0 a x ∧
    ∃ b, R ≤ Axis.dist a b ∧ access (offsets R) a b x
def condBig (R : ℕ) (p : ℝ) := avg p (hit (big R)) / p
theorem union_arm (q : Param) (R : ℕ) :
    condBig R q.p ≤ (((2:ℝ)*R+1)^2) * (arm q R/q.p) := by
  have h := unionLe q (offsets R) (offsets R) (big R)
    (fun a => ray (offsets R) a R) (by
      rintro x ⟨a,ha,_,b,hb,hab⟩
      obtain ⟨z,hz,g⟩ := Axis.cut a R hab (by simp) hb
      exact ⟨a,ha,z,hz,Conn.mono g (fun _ t => t.1)⟩)
  have ht := h.trans (sum_le_sum (fun a _ => rayLe q (offsets R) a R))
  rw [sum_const,nsmul_eq_mul] at ht
  have hc : (offsets R).card = (2*R+1)*(2*R+1) := by
    simp only [offsets,card_product,Int.card_Icc]
    congr 1 <;> omega
  rw [hc] at ht
  push_cast at ht
  rw [condBig,← mul_div_assoc,sq]
  exact div_le_div_of_nonneg_right ht q.hp.le

theorem one_site_arm (q : Param) (hr : 1 ≤ R) :
    arm q R / q.p ≤ 64*(R:ℝ)^2 * exp (-(R:ℝ)*zeta q) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
  have hp := q.hp
  have ht : 1 ≤ ((r+1:ℕ):ℝ) := by simp
  by_cases h : 8*((r:ℝ)+1)*q.p ≤ 1
  · apply (div_le_div_of_nonneg_right (tiny q r h) hp.le).trans
    rw [pow_succ q.p (r+1),← mul_assoc,mul_div_cancel_right₀ _ hp.ne']
    apply mul_le_mul _ (p_exp q (r+1)) (by positivity) (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  · apply (div_le_iff₀ hp).mpr
    apply (upper q (r+1) (by omega)).trans
    push_cast
    apply (le_mul_of_one_le_right (by positivity) (le_of_not_ge h)).trans_eq
    ring
#print axioms union_arm
#print axioms one_site_arm
end Press
