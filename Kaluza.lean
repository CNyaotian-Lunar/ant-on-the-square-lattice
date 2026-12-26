import RSum
namespace Ant.Kaluza
open Finset
noncomputable section

-- q i is the coefficient of z^(i+1) in 1-1/A. Only the convolution equations are used.
def FirstReturn (a q : ℕ → ℝ) : Prop :=
  ∀ n, a (n+1) = ∑ i ∈ range (n+1), q i * a (n-i)

def Ratio (a : ℕ → ℝ) : Prop :=
  ∀ i j, i ≤ j → a (i+1) * a j ≤ a i * a (j+1)

theorem nonneg {a q : ℕ → ℝ} (norm : a 0 = 1)
    (pos : ∀ n, 0 < a n) (ratio : Ratio a) (h : FirstReturn a q) :
    ∀ n, 0 ≤ q n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := h n
    rw [sum_range_succ,Nat.sub_self,norm,mul_one] at eq
    cases n with
    | zero =>
      simp only [sum_range_zero,zero_add] at eq
      rw [← eq]
      exact le_of_lt (pos _)
    | succ n =>
      have step :
          (∑ i ∈ range (n+1), q i * a (n+1-i)) * a (n+1) ≤
          (∑ i ∈ range (n+1), q i * a (n-i)) * a (n+2) := by
        rw [sum_mul,sum_mul]
        refine sum_le_sum (fun i hi => ?_)
        have hi' := mem_range.mp hi
        rw [show n+1-i = n-i+1 by omega,mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_left (ratio (n-i) (n+1) (by omega)) (ih i hi')
      rw [← h n,mul_comm (a (n+1)) (a (n+2))] at step
      have m := le_of_mul_le_mul_right step (pos _)
      rw [eq] at m
      simpa only [add_sub_cancel_left] using sub_nonneg.mpr m

-- u_n are the coefficients of 1/(1-tR); A=(1-tR)/(1-z)
theorem decreasing {a u : ℕ → ℝ} (norm : a 0 = 1)
    (pos : ∀ n, 0 < a n) (ratio : Ratio a) (u0 : u 0 = 1)
    (conv : ∀ n, (∑ i ∈ range (n+1), u i * a (n-i)) = 1) :
    ∀ n, u (n+1) ≤ u n := by
  let q := fun i => u i - u (i+1)
  have recq : FirstReturn a q := by
    intro n
    have e := conv (n+1)
    rw [sum_range_succ',Nat.sub_zero,u0,one_mul] at e
    simp only [Nat.succ_sub_succ_eq_sub] at e
    simp only [q,sub_mul,sum_sub_distrib,conv n]
    exact eq_sub_of_add_eq' e
  exact fun i => sub_nonneg.mp (nonneg norm pos ratio recq i)

#print axioms nonneg
#print axioms decreasing
end
end Ant.Kaluza
