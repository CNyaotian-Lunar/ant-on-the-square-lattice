import SlopeFinal
open AntCycle AntTrial Classical Finset Axis Real Fuse
noncomputable section
namespace SqPath
variable (X L : Plane → ℝ) (P : Plane → Prop)
theorem length {a b : Plane} (h : Simple P a b)
    (nn : ∀ z, 0 ≤ L z)
    (e : ∀ u v, P u → P v → Near u v → |X u-X v| ≤ L u + L v)
    (A : Finset Plane) (ha : ∀ z, P z → z ∈ A) :
    |X a-X b| + L a + L b ≤ 2 * ∑ z ∈ A, L z := by
  induction h generalizing A with
  | @stay P a hp =>
    have g := single_le_sum (f:=L) (fun z _ => nn z) (ha a hp)
    rw [sub_self,abs_zero]; linarith
  | @step P a y b hp m tail ih =>
    have k := ih (fun u v hu hv => e u v hu.1 hv.1) (A.erase a) (fun z hz => mem_erase.mpr ⟨hz.2,ha z hz.1⟩)
    have t := e a y hp tail.conn.start.1 m
    have s := add_sum_erase A L (ha a hp)
    linarith only [k,t,s,abs_sub_le (X a) (X y) (X b)]

theorem cs {I : Type} (s : Finset I) (f : I → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
variable {R : ℕ} (q : Param) (f : Config R → ℝ) (S : Finset Plane) (t : Plane) (x : ↥S → Bool)
def edge (u : Plane) (d : Bool) :=
  if world S t x u = some true ∧ world S t x (u+dir d) = some true then
    (coord q f S t x (u+dir d) - coord q f S t x u)^2 else 0
theorem edge_nn (u : Plane) (d : Bool) : 0 ≤ edge q f S t x u d := by
  unfold edge; split <;> positivity
def loadV (u : Plane) := sqrt (∑ d : Bool, edge q f S t x u d)
theorem edge_le (u : Plane) (d : Bool) (h : world S t x u = some true)
    (g : world S t x (u+dir d) = some true) :
    |coord q f S t x (u+dir d) - coord q f S t x u| ≤ loadV q f S t x u := by
  have k := single_le_sum (f:=edge q f S t x u) (fun d _ => edge_nn q f S t x u d) (mem_univ d)
  have p := sqrt_le_sqrt k
  conv_lhs at p => rw [edge,if_pos ⟨h,g⟩,sqrt_sq_eq_abs]
  exact p
theorem adj (a b : Plane) (h : world S t x a = some true) (g : world S t x b = some true)
    (e : Near a b) :
    |coord q f S t x a - coord q f S t x b| ≤ loadV q f S t x a + loadV q f S t x b := by
  by_cases z : a = b
  · rw [z,sub_self,abs_zero]; exact add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have m : (∃ d, b = a+dir d) ∨ (∃ d, a = b+dir d) := by
    obtain ⟨⟨d,l⟩,eq⟩ := jump_exists a b e z
    cases l
    · right; exact ⟨d,by rw [eq]; cases d <;> ext <;> simp [dir,jumps]⟩
    · left; exact ⟨d,by rw [eq]; cases d <;> rfl⟩
  rcases m with ⟨d,rfl⟩|⟨d,rfl⟩
  · rw [abs_sub_comm]; exact (edge_le q f S t x a d h g).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  · exact (edge_le q f S t x b d g h).trans (le_add_of_nonneg_left (sqrt_nonneg _))
end SqPath
#print axioms SqPath.adj
