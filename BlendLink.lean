import RenewBlend
import Mathlib.Algebra.BigOperators.Intervals
namespace Ant.Kaluza
open Finset
noncomputable section
theorem bridge {a : ℕ → ℝ} {r : ℕ → ℚ} (norm : a 0 = 1)
    (diff : ∀ i, (r i : ℝ) = a i - a (i+1)) (t : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), geom r t i * blend a t (n-i)) = 1 := by
  have h0 : blend a t 0 = 1 := by simp [blend,norm]
  induction n with
  | zero => simp [h0,geomZero]
  | succ n ih =>
    rw [sum_range_succ,Nat.sub_self,h0,mul_one,geomStep,
      ← sum_range_reflect (fun i => t * (r i : ℝ) * geom r t (n-i)) (n+1),
      ← sum_add_distrib]
    refine Eq.trans ?_ ih
    apply sum_congr rfl
    intro i hi
    have k := mem_range.mp hi
    simp only [Nat.add_sub_cancel,diff,show n-(n-i)=i by omega,
      show n+1-i=n-i+1 by omega,blend]
    ring

def slope (r : ℕ → ℚ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ range (n+1), t^k * (powerCoeff r (k+1) (n+1) : ℝ)

theorem slopeGeom (r : ℕ → ℚ) (t : ℝ) (n : ℕ) :
    t * slope r n t = geom r t (n+1) := by
  rw [geom,sum_range_succ',slope,mul_sum]
  simp only [show powerCoeff r 0 (n+1) = 0 by simp [powerCoeff],Rat.cast_zero,mul_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem slopeRule {a : ℕ → ℝ} {r : ℕ → ℚ} (norm : a 0 = 1) (pos : ∀ i, 0 ≤ a i)
    (dec : Antitone a) (h : Ratio a) (diff : ∀ i, (r i : ℝ) = a i - a (i+1))
    {t : ℝ} (p : 0 < t) (q : t < 1) (n : ℕ) :
    0 ≤ slope r n t ∧ slope r (n+1) t ≤ slope r n t := by
  have e := blendRule norm pos dec h p.le q (bridge norm diff t)
  constructor
  · apply le_of_mul_le_mul_left _ p
    rw [mul_zero,slopeGeom]
    exact (e n).1
  · apply le_of_mul_le_mul_left _ p
    rw [slopeGeom,slopeGeom]
    exact (e (n+1)).2
#print axioms slopeRule
end
end Ant.Kaluza
