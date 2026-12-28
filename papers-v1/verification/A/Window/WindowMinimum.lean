import WindowUpper
import WindowLS
open AntCycle Classical Finset
noncomputable section
namespace Axis
abbrev Config (R : ℕ) := Offset R → Bool
abbrev Row (R : ℕ) := Bool × Config (R+1)
variable (q : Param) {R : ℕ}
def opened (i : Row R) := i.2 (inside (origin R)) && i.2 (along i.1 (origin R))
def A (R : ℕ) : Matrix (Row R) (Config R) ℝ := Matrix.of fun i j =>
  if opened i then
    (if j = fun z => i.2 (along i.1 z) then (1:ℝ) else 0) -
    (if j = fun z => i.2 (inside z) then (1:ℝ) else 0)
  else 0
def rhs (i : Row R) : ℝ := if opened i then -(if i.1 then 1 else 0) else 0
def weights (i : Row R) := mass q.p i.2 / q.p^2
theorem row_cost (x : Config R → ℝ) (i : Row R) :
    ((∑ j, A R i j * x j) - rhs i)^2 = planeCost x i.1 i.2 := by
  unfold planeCost
  change _ = if opened i then _ else _
  cases h : opened i <;> simp [A,h,rhs,sub_mul,sum_sub_distrib,ite_mul]
  ring
theorem cost_is_rho (x : Config R → ℝ) :
    WindowLS.cost (A R) (weights q) rhs x = rho q.p x := by
  unfold WindowLS.cost rho
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  rw [conditional,open_mass,avg,sum_div]
  apply sum_congr rfl
  intro w _
  rw [row_cost,weights]
  simp only [div_mul_eq_mul_div]
theorem attained (R : ℕ) : IsLeast (Set.range (rho (R:=R) q.p)) (H q R) := by
  have hw (i : Row R) : 0 < weights q i := by
    apply div_pos _ (pow_pos q.hp _)
    apply prod_pos
    intro j _
    unfold bit
    split
    · exact q.hp
    · exact sub_pos.mpr q.hu
  obtain ⟨x,h⟩ := WindowLS.real_min (A R) (weights q) rhs hw
  simp_rw [cost_is_rho] at h
  have e : IsLeast (Set.range (rho (R:=R) q.p)) (rho q.p x) := by
    refine ⟨Set.mem_range_self _,?_⟩
    rintro _ ⟨y,rfl⟩
    exact h y
  rw [H,e.csInf_eq]
  exact e
theorem least_upper (R : ℕ) : ∃ f : Config R → ℝ,
    rho q.p f = H q R ∧ (∀ g : Config R → ℝ, rho q.p f ≤ rho q.p g) ∧
    rho q.p f ≤ 8192*((R:ℝ)+1)^5*Real.exp (-(R:ℝ)*zeta q) := by
  obtain ⟨f,h⟩ := (attained q R).1
  exact ⟨f,h,fun g => h.le.trans ((attained q R).2 (Set.mem_range_self g)),h.le.trans (H_upper q R)⟩
end Axis
#print axioms Axis.least_upper
#check Axis.least_upper

