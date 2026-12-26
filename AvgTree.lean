import TreeOSSS
namespace Ant.Site
open Finset
noncomputable section
theorem averaged {p : unitInterval} {s : Finset Point} {f : Field} {N : ℕ}
    (hn : 0 < N) (cf : cyl f) (bf : binaryF f) (mf : rising f)
    (r : ℕ → Point → ℝ) (tree : ∀ k ∈ range N, Reads p s f (r k))
    {K : ℝ} (hk : 0 ≤ K) (bound : ∀ y ∈ s, K * ∑ k ∈ range N, r k y ≤ N) :
    K * joint p f f ≤ ∑ y ∈ s, covAt p f y := by
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  calc
    _ = K * ∑ _k ∈ range N, joint p f f := by simp; ring
    _ ≤ K * ∑ k ∈ range N, budget p s f (r k) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k h => osss (tree k h) cf bf cf mf) hk
    _ ≤ _ := by
      unfold budget
      rw [sum_comm,mul_sum,mul_sum]
      apply sum_le_sum
      intro y hy
      rw [← sum_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (bound y hy) (influenceNonneg p y cf mf)
#print axioms averaged
end
end Ant.Site
