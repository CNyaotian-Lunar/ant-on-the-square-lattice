import DensityCore
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Ant.BV
noncomputable section
open MeasureTheory

theorem integralEval (s : Coefs) (j : ℕ) :
    (∫ x : ℝ in (0:ℝ)..1, x^j * evalR s x) = (area s j : ℝ) := by
  induction s generalizing j with
  | nil => simp [evalR,area]
  | cons a s ih =>
    have split (x : ℝ) : x^j * evalR (a::s) x =
        x^j * (a : ℝ) + x^(j+1) * evalR s x := by
      rw [evalR,mul_add,pow_succ,mul_assoc]
    have c1 : Continuous (fun x : ℝ => x^j * (a : ℝ)) :=
      (continuous_id.pow j).mul continuous_const
    have c2 : Continuous (fun x : ℝ => x^(j+1) * evalR s x) :=
      (continuous_id.pow (j+1)).mul (contEval s)
    simp only [split]
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ih,intervalIntegral.integral_mul_const,integral_pow,area]
    simp [div_eq_mul_inv,mul_comm]

theorem densityArea (n : ℕ) :
    (∫ x in (0:ℝ)..1, density n x) = (signedPartial (n+1) : ℝ) := by
  have h := integralEval (combined (words (n+1))) 0
  rw [partialIdentity _ _ (existsPoly (n+1))] at h
  simpa only [pow_zero,one_mul,density] using h

def up (c : ℝ) (n : ℕ) := (∫ x in c..1, density n x) / ((n:ℝ)+1)
def down (c : ℝ) (n : ℕ) := (∫ x in (0:ℝ)..c, 1 - density n x) / ((n:ℝ)+1)

theorem decomposition (c : ℝ) (n : ℕ) (s : Coefs) (hs : represents (n+1) s) :
    (area s 0 : ℝ) = c + err (up c) n - err (down c) n := by
  have hc : Continuous (density n) := contEval _
  have ci : Continuous (fun _ : ℝ => (1:ℝ)) := continuous_const
  have nz : (n:ℝ)+1 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  rw [partialIdentity _ _ hs,← densityArea,← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 c) (hc.intervalIntegrable c 1)]
  unfold err up down
  rw [times_eq,times_eq,Nat.cast_succ,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz,
    intervalIntegral.integral_sub (ci.intervalIntegrable 0 c) (hc.intervalIntegrable 0 c),
    intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul,mul_one]
  abel

theorem fromDensity (c : ℝ) (hu : windows (up c)) (hd : windows (down c)) :
    HasSum series c ∧ Summable (fun n => |series n|) :=
  sumFromWindows c _ _ hu hd (decomposition c)
#print axioms integralEval
#print axioms decomposition
#print axioms fromDensity
end
end Ant.BV
