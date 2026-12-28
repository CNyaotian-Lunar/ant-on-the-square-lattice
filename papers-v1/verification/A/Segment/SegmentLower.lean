import SegmentMean
open AntCycle Classical Finset
noncomputable section
namespace Axis
variable (q : Param) {R : ℕ} (f : Config R → ℝ) (l i : ℕ)
theorem cost_nn (d : Bool) : 0 ≤ avg q.p (planeCost f d) := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (pos_mass q x).le
  unfold planeCost
  split <;> positivity
theorem single_bound (hl : l ≤ R+1) (hi : i < l) :
    q.p^R * (avg q.p (stepRes f l i))^2 ≤ rho q.p f := by
  have hp := q.hp
  have e := force_le q (stripSites (R+1) l i) (planeCost f true)
    (by intro x; unfold planeCost; split <;> positivity)
  have g := jensen q (stepRes f l i)
  simp_rw [squared f l i hi] at g
  have h := pow_le_pow_of_le_one hp.le q.hu.le
    (show (stripSites (R+1) l i).card ≤ R+2 from (stripCard l i).trans (by omega))
  rw [pow_add] at h
  rw [rho,Fintype.sum_bool,conditional,conditional,open_mass,open_mass]
  apply le_add_of_le_of_nonneg _ (div_nonneg (cost_nn q f false) (sq_nonneg _))
  rw [le_div_iff₀ (pow_pos hp _),mul_right_comm]
  exact (mul_le_mul h g (sq_nonneg _) (pow_pos hp _).le).trans e
def totalMean := ∑ j ∈ range l, avg q.p (stepRes f l j)
theorem total_eq (hl : R ≤ l) : totalMean q f l = l + (meanAt q f R R - meanAt q f R 0) := by
  unfold totalMean
  simp_rw [stepMean]
  rw [sum_add_distrib,sum_range_sub,sameStart q f l hl,sameEnd q f l hl]
  simp
theorem total_bound (hl : l ≤ R+1) :
    q.p^R * (totalMean q f l)^2 ≤ ((R:ℝ)+1)^2 * rho q.p f := by
  have hp := q.hp
  have g := sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1:ℝ))
    (fun j => avg q.p (stepRes f l j))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at g
  have h := sum_le_sum (s:=range l) (fun i hi => single_bound q f l i hl (mem_range.mp hi))
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at h
  apply (mul_le_mul_of_nonneg_left g (pow_pos hp R).le).trans
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  rw [← mul_assoc,← pow_two]
  have t : (l:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast hl
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 2)
  rw [rho,Fintype.sum_bool,conditional,conditional,open_mass,open_mass]
  exact add_nonneg (div_nonneg (cost_nn q f _) (sq_nonneg _)) (div_nonneg (cost_nn q f _) (sq_nonneg _))
theorem segment_bound : q.p^R / (4*((R:ℝ)+1)^2) ≤ rho q.p f := by
  have hp := q.hp
  have g : totalMean q f (R+1) = totalMean q f R + 1 := by
    rw [total_eq q f _ (by omega),total_eq q f _ le_rfl]
    push_cast; ring
  have e := total_bound q f R (by omega)
  have h := total_bound q f (R+1) le_rfl
  rw [g] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [e,h,mul_nonneg (pow_pos hp R).le (sq_nonneg (2*totalMean q f R+1))]
theorem H_lower (R : ℕ) : q.p^R / (4*((R:ℝ)+1)^2) ≤ H q R := by
  obtain ⟨f,h⟩ := (attained q R).1
  exact (segment_bound q f).trans_eq h
end Axis
#print axioms Axis.H_lower
#check Axis.H_lower
