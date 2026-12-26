import TailMoment
namespace Ant.Kaluza
open Finset
noncomputable section
variable {r b : ℕ → ℝ}
theorem detStep (h : FirstReturn b r) (norm : b 0 = 1)
    (mr : Moments r) (n : ℕ)
    (prev : ∀ j < n, b (j+1) * b n ≤ b j * b (n+1)) :
    b (n+1) * b (n+1) ≤ b n * b (n+2) := by
  have T (j : ℕ) : b (j+1) = r 0 * b j +
      ∑ i ∈ range j, r (i+1) * b (j-1-i) := by
    rw [h j,sum_range_succ']
    simp only [Nat.sub_zero, Nat.sub_add_eq, Nat.sub_right_comm j _ 1,add_comm]
  cases n with
  | zero =>
    have e := T 1
    simp [norm] at e
    have z := h 0
    simp [norm] at z
    rw [norm,one_mul,e,z]
    linarith [mr.pos 1]
  | succ k =>
    let n := k+1
    let D := fun i => b (n-i) * b n - b (n-1-i) * b (n+1)
    have neg (i : ℕ) (hi : i ∈ range n) : D i ≤ 0 := by
      have e := mem_range.mp hi
      unfold D
      rw [show n-i = n-1-i+1 by omega]
      exact sub_nonpos.mpr (prev _ (by omega))
    have id (f : ℕ → ℝ) :
        (∑ i ∈ range (n+1), f i * b (n-i)) * b n -
        (∑ i ∈ range n, f i * b (n-1-i)) * b (n+1) =
        (∑ i ∈ range n, f i * D i) + f n * b n := by
      rw [sum_range_succ, Nat.sub_self,norm,mul_one,add_mul,sum_mul,sum_mul]
      simp only [D,mul_sub,← mul_assoc,sum_sub_distrib]
      ring
    have zero := id r
    rw [← h n,show (∑ i ∈ range n, r i * b (n-1-i)) = b n by exact (h k).symm] at zero
    have z : 0 ≤ (∑ i ∈ range n, r (i+1) * D i) + r (n+1) * b n := by
      rcases (mr.pos n).eq_or_lt with eq|pos
      · have van (i : ℕ) (hi : i ≤ n) : r (i+1) = 0 := by
          induction hi using Nat.decreasingInduction with
          | self => exact le_antisymm ((mr.step n).trans eq.ge) (mr.pos _)
          | of_succ i _ ih =>
            have e := mr.logconvex i
            rw [ih,mul_zero] at e
            nlinarith
        rw [sum_eq_zero (fun i hi => by rw [van i (mem_range.mp hi).le,zero_mul]),
          van n le_rfl,zero_mul,add_zero]
      · apply le_of_mul_le_mul_left _ pos
        rw [mul_zero,mul_add]
        have cmp := sum_le_sum (s := range n) (fun i hi =>
          mul_le_mul_of_nonpos_right (mr.ratio i n (mem_range.mp hi).le) (neg i hi))
        simp only [mul_assoc, mul_left_comm _ (r n), mul_left_comm _ (r (n+1)), ← mul_sum] at cmp
        have w := congrArg (fun x => r (n+1) * x) zero
        dsimp at w
        linarith
    rw [← id (fun i => r (i+1))] at z
    change b (n+1) * b (n+1) ≤ b n * b (n+1+1)
    have u := T (n+1)
    rw [Nat.add_sub_cancel] at u
    have v := T n
    rw [← sub_eq_iff_eq_add'.mpr u, ← sub_eq_iff_eq_add'.mpr v] at z
    linarith
#print axioms detStep
end
end Ant.Kaluza
