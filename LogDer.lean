import ProdSeq
namespace Ant.Kaluza
open Finset
noncomputable section
def Xr (r : ℕ → ℚ) : Seq
| 0 => 0
| n+1 => r n
def pw (r : ℕ → ℚ) (k n : ℕ) : ℝ := (powerCoeff r k n : ℝ)

theorem stepPow (r : ℕ → ℚ) (k : ℕ) : pw r (k+1) = times (Xr r) (pw r k) := by
  funext n
  rw [times,sum_range_succ']
  simp only [pw,powerCoeff,castSum,Xr,Rat.cast_mul,zero_mul,add_zero]

theorem powerDer (r : ℕ → ℚ) (k : ℕ) :
    euler (pw r (k+1)) = scale ((k:ℝ)+1) (times (euler (Xr r)) (pw r k)) := by
  induction k with
  | zero =>
    have h : euler (pw r 0) = 0 := by
      funext n
      cases n <;> simp [pw,powerCoeff,euler]
    rw [stepPow,deriv,h]
    funext n
    simp [times,scale]
  | succ k ih =>
    rw [stepPow r (k+1),deriv,ih,comm (Xr r) (scale _ _),leftScale,assoc,
      comm (pw r k) (Xr r),← stepPow]
    funext n
    simp only [Pi.add_apply,scale,Nat.cast_succ]
    ring

def logD (r : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range n, (n:ℝ) * pw r (i+1) n / ((i:ℝ)+1)

theorem logIdentity (r : ℕ → ℚ) (n : ℕ) :
    logD r n = times (euler (Xr r)) (geom r 1) n := by
  have term (i : ℕ) : (n:ℝ) * pw r (i+1) n / ((i:ℝ)+1) =
      times (euler (Xr r)) (pw r i) n := by
    change euler (pw r (i+1)) n / _ = _
    rw [powerDer,scale,mul_div_cancel_left₀ _ (ne_of_gt
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg i) zero_lt_one))]
  simp only [logD,term,times]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum]
  cases j with
  | zero => simp [euler]
  | succ j =>
    rw [← extend r 1 (n-(j+1)) n (by have := mem_range.mp hj; omega)]
    simp [pw]

theorem actual (p : ℚ) (n : ℕ) : (dLog p n : ℝ) = logD (renewal p) n := by
  rw [dLog,castSum]
  simp [logD,pw]

#print axioms logIdentity
#print axioms actual
end
end Ant.Kaluza
