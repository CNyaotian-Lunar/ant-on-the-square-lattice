import Cuts
namespace Ant.Site
open Finset Direction
noncomputable section
theorem driftBound (n : ℕ) (ω : Env) : |drift n ω| ≤ (8:ℤ)^n * n := by
  induction n generalizing ω with
  | zero => simp [drift]
  | succ n ih =>
    have e : |flux ω| ≤ 1 := by
      rw [show flux ω = gate west ω - gate east ω from rfl]
      unfold gate
      split <;> split <;> decide
    rw [drift]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 8^n)]
    have f := mul_le_mul_of_nonneg_left e (by positivity : (0:ℤ) ≤ 8^n)
    rw [walk8,pow_succ,Nat.cast_succ]
    have a := abs_le.mp (ih ω)
    have b := abs_le.mp (ih (move ω east))
    have c := abs_le.mp (ih (move ω west))
    have d := abs_le.mp (ih (move ω north))
    have t := abs_le.mp (ih (move ω south))
    rw [abs_eq_max_neg,← max_add_add_right]
    have pp : 0 ≤ (8:ℤ)^n := by positivity
    exact max_le (by linarith) (by linarith)

def squareE (N n : ℕ) (ω : Env) : ℝ :=
  ∑ x ∈ square N, (localE (8^n) (drift n) (relative ω x) : ℝ)

theorem squareCS (N n : ℕ) (ω : Env) :
    (∑ x ∈ square N, (width (8^n) (drift n) (relative ω x) : ℝ))^2 ≤
    (N:ℝ)^2 * squareE N n ω := by
  have t := sum_mul_sq_le_sq_mul_sq (square N) (fun _ => (1:ℝ))
    (fun x => (width (8^n) (drift n) (relative ω x) : ℝ))
  simp only [one_mul,one_pow,sum_const, nsmul_eq_mul,mul_one,squareCard,Nat.cast_mul] at t
  apply t.trans
  rw [pow_two (N:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro x _
  exact_mod_cast widthSq (8^n) (drift n) (relative ω x)
#print axioms squareCS
end
end Ant.Site
