import Cylinder
import Energy
namespace Ant.Kaluza
open Direction Finset
noncomputable section
theorem msdZero (p : ℚ) : msd p 0 = 0 := by
  have e : sq 0 = mono [] 0 := by funext ω; simp [sq,mono]
  simp [msd,Y,e,expectMono p [] 0 (by simp)]

theorem msdOne (p : ℚ) : msd p 1 = p^2/4 := by
  have eq (d : Direction) : expect p (gate d) = p^2 := by
    have e : gate d = mono [origin,step d] 1 := by
      funext ω
      simp [gate,mono,lit]
    rw [e,expectMono p _ _ (by cases d <;> decide)]
    simp [moment]
  have e : sq 1 = fun ω => 1 * gate east ω + 1 * gate west ω := by
    funext ω
    simp [sq,sqStep,drift,crossTerm,walk8]
  rw [msd,Y,e,expectLin p (gateC east) (gateC west),eq,eq]
  push_cast
  ring

theorem increment (p : ℚ) (hp : 0 < p) (n : ℕ) :
    primal (renewal p) n = 4 / (p:ℝ)^2 * ((msd p (n+1):ℝ) - msd p n) := by
  induction n with
  | zero =>
    have h : (p:ℝ) ≠ 0 := (Rat.cast_pos.mpr hp).ne'
    simp [primal,msdOne,msdZero]
    field_simp
  | succ n ih =>
    have e := diffA (renewal p) n
    rw [ih,renewal] at e
    push_cast at e
    simp only [div_eq_mul_inv] at e ⊢
    linarith

theorem walkTotal (p : ℚ) (hp : 0 < p) (n : ℕ) :
    (∑ i ∈ range n, primal (renewal p) i) = 4 / (p:ℝ)^2 * (msd p n : ℝ) := by
  simp only [increment p hp, ← mul_sum, sum_range_sub (fun k => (msd p k : ℝ)),msdZero,Rat.cast_zero,sub_zero]
#print axioms walkTotal
end
end Ant.Kaluza
