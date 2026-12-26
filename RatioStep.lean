import Blend
namespace Ant.Kaluza
noncomputable section

structure Moments (a : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ a i
  step : ∀ i, a (i+1) ≤ a i
  logconvex : ∀ i, a (i+1) * a (i+1) ≤ a i * a (i+2)

theorem Moments.dec {a : ℕ → ℝ} (h : Moments a) : Antitone a :=
  antitone_nat_of_succ_le h.step

theorem Moments.ratio {a : ℕ → ℝ} (h : Moments a) : Ratio a := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j _ ih =>
    rcases (h.pos j).eq_or_lt with z|p
    · have e : a (j+1) = 0 := le_antisymm ((h.step j).trans z.ge) (h.pos _)
      rw [e,mul_zero]
      exact mul_nonneg (h.pos _) (h.pos _)
    · apply le_of_mul_le_mul_right _ p
      have e := mul_le_mul_of_nonneg_right ih (h.pos (j+1))
      have k := mul_le_mul_of_nonneg_left (h.logconvex j) (h.pos i)
      linarith

theorem Moments.shift {a b : ℕ → ℝ} (h : Moments a)
    (k : ∀ i, b (i+1) = a i) (b0 : b 0 = 1) (small : a 0 ≤ 1)
    (cs : a 0 * a 0 ≤ a 1) : Moments b := by
  constructor
  · intro i
    cases i with
    | zero => rw [b0]; exact zero_le_one
    | succ i => rw [k]; exact h.pos i
  · intro i
    cases i with
    | zero => rw [b0,k]; exact small
    | succ i => rw [k,k]; exact h.step i
  · intro i
    cases i with
    | zero => rw [b0,k,k 1,one_mul]; exact cs
    | succ i => rw [k (i+1),k i,k (i+2)]; exact h.logconvex i
#print axioms Moments.ratio
#print axioms Moments.shift
end
end Ant.Kaluza
