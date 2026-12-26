import RateThick
namespace Ant.Site
open Real
noncomputable section
def Doubles (a : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 < n →
  a (2*n) ≤ 9*(n:ℝ)^2 * (a n)^2

theorem amplify (a : ℕ → ℝ) (p : ∀ n, 0 ≤ a n) (d : Doubles a)
    (n : ℕ) (hn : 0 < n) (seed : 36*(n:ℝ)^2*a n ≤ exp (-1)) (j : ℕ) :
    36*((2^j*n:ℕ):ℝ)^2*a (2^j*n) ≤ exp (-((2:ℝ)^j)) := by
  induction j with
  | zero => simpa using seed
  | succ j ih =>
    let k := 2^j*n
    have b := mul_le_mul_of_nonneg_left (d k (by unfold k; positivity))
      (show 0 ≤ 36*((2*k:ℕ):ℝ)^2 by positivity)
    have u : 0 ≤ 36*(k:ℝ)^2*a k :=
      mul_nonneg (by positivity) (p _)
    have e := pow_le_pow_left₀ u ih 2
    rw [pow_succ (2:ℕ) j, mul_comm (2^j:ℕ) 2,mul_assoc (2:ℕ) _ n]
    change 36*((2*k:ℕ):ℝ)^2*a (2*k) ≤ _
    apply b.trans
    rw [pow_succ (2:ℝ) j,show -((2:ℝ)^j*2) = -((2:ℝ)^j) + -((2:ℝ)^j) by ring,exp_add,← pow_two]
    apply le_trans _ e
    push_cast
    exact le_of_eq (by ring)

theorem dyadicRate (a : ℕ → ℝ) (p : ∀ n, 0 ≤ a n) (d : Doubles a)
    (n : ℕ) (hn : 0 < n) (seed : 36*(n:ℝ)^2*a n ≤ exp (-1)) (M : ℕ) :
    ∃ N ≥ M, (N:ℝ)*a N ≤ exp (-((N:ℝ)/n)) := by
  obtain ⟨j,e⟩ := pow_unbounded_of_one_lt M (by decide : 1 < (2:ℕ))
  let N := 2^j*n
  have g : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from Nat.one_le_iff_ne_zero.mpr (by unfold N; positivity))
  refine ⟨N,e.le.trans (Nat.le_mul_of_pos_right _ hn),?_⟩
  have f : (N:ℝ)/n = (2:ℝ)^j := by
    unfold N
    push_cast
    exact mul_div_cancel_right₀ _ (by positivity)
  rw [f]
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (N:ℝ) ≤ 36*(N:ℝ)^2)
    (p N)).trans (amplify a p d n hn seed j)
#print axioms dyadicRate
end
end Ant.Site
