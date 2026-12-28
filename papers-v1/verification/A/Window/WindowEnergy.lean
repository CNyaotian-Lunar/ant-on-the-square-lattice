import WindowCenter
open AntCycle AntTrial Classical Finset Real
noncomputable section
namespace Axis
variable (q : Param) (R : ℕ)
def H := sInf (Set.range (rho (R:=R) q.p))
def factor := 4*(2*(R:ℝ)+1)^2
theorem cost_control (d : Bool) (x : Offset (R+1) → Bool) :
    planeCost (@center R) d x ≤ (2*(R:ℝ)+1)^2 *
      (hit (ray (offsets (R+1)) 0 (R+1)) x + hit (ray (offsets (R+1)) (dir d) (R+1)) x) := by
  have h : planeCost (@center R) d x ≤ (2*(R:ℝ)+1)^2 := by
    unfold planeCost
    split
    · apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*(R:ℝ)+1),abs_le]
      have g := abs_le.mp (central (R:=R) (fun i => x (inside i)))
      have k := abs_le.mp (central (R:=R) (fun i => x (along d i)))
      split <;> constructor <;> linarith
    · positivity
  unfold hit
  split_ifs with e g g
  · nlinarith [sq_nonneg (2*(R:ℝ)+1)]
  · simpa using h
  · simpa using h
  · simp [zero_cost d x e g]
theorem H_le : H q R ≤ factor R * arm q (R+1) / q.p^2 := by
  have hp := q.hp
  have ctl (d : Bool) : conditional q.p (@center R) d ≤
      (2*(R:ℝ)+1)^2 * (arm q (R+1)+arm q (R+1)) / q.p^2 := by
    rw [conditional,open_mass]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (avg_mono q.hp.le q.hu.le (cost_control R d)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (add_le_add (rayLe q (offsets (R+1)) 0 _) (rayLe q (offsets (R+1)) (dir d) _))
      (sq_nonneg (2*(R:ℝ)+1)))
    simp only [avg,mul_left_comm (mass q.p _) ((2*(R:ℝ)+1)^2),mul_add,sum_add_distrib,mul_sum]
    apply le_of_eq
    ring
  apply le_trans _ (show rho q.p (@center R) ≤ _ by
    rw [rho,Fintype.sum_bool]
    exact (add_le_add (ctl true) (ctl false)).trans_eq (by unfold factor; ring))
  apply csInf_le _ (Set.mem_range_self _)
  refine ⟨0,?_⟩
  rintro _ ⟨F,rfl⟩
  apply sum_nonneg
  intro d _
  rw [conditional,open_mass]
  apply div_nonneg _ (sq_nonneg _)
  have h := avg_mono q.hp.le q.hu.le (f:=fun _ => 0) (g:=planeCost F d) (by
    intro x; unfold planeCost; split <;> positivity)
  simpa [avg] using h
theorem H_exp : H q R ≤ factor R * (8*((R:ℝ)+1)*exp (-((R:ℝ)+1)*zeta q)) / q.p^2 := by
  have h := upper q (R+1) (by omega)
  push_cast at h
  exact (H_le q R).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by unfold factor; positivity)) (sq_nonneg _))
end Axis
#print axioms Axis.H_exp

