import RSum
namespace Ant.BV
noncomputable section

def evalR : Coefs → ℝ → ℝ
  | [],_ => 0
  | a::s,x => (a:ℝ) + x * evalR s x

theorem evalCast (s : Coefs) (p : ℚ) : evalR s (p : ℝ) = (ev s p : ℝ) := by
  induction s with
  | nil => simp [ev,evalR]
  | cons a s ih => rw [ev,evalR,ih,Rat.cast_add,Rat.cast_mul]

theorem contEval (s : Coefs) : Continuous (evalR s) := by
  induction s with
  | nil => exact continuous_const
  | cons a s ih => exact continuous_const.add (continuous_id.mul ih)

def density (n : ℕ) := evalR (combined (words (n+1)))

theorem densityRat (n : ℕ) (p : ℚ) (hp : 0 < p) :
    density n (p : ℝ) = (dLog p (n+1) : ℝ) := by
  unfold density
  rw [evalCast,existsPoly _ _ hp]

theorem times_eq (x : ℝ) (n : ℕ) : times x n = (n : ℝ) * x := by
  induction n with
  | zero => simp [times]
  | succ n ih => simp only [times,ih,Nat.cast_succ,add_mul,one_mul]
end
end Ant.BV
