import BlendLink
namespace Ant.Kaluza
open Finset Filter Topology
noncomputable section
theorem dualLower {a b : ℕ → ℝ} (ha : Antitone a) (hb : Antitone b)
    (b0 : b 0 = 1) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (conv : ∀ k, (∑ i ∈ range (k+1), b i * a (k-i)) = 1)
    (hs : Summable a) (n : ℕ) : 1 ≤ b n * ∑' i, a i := by
  have step (k : ℕ) : 1 ≤ b n * (∑' i, a i) + (n : ℝ) * a k := by
    let f := fun i => b n * a (k+n-i) + if i < n then a k else 0
    have cmp : 1 ≤ ∑ i ∈ range (k+n+1), f i := by
      rw [← conv (k+n)]
      apply sum_le_sum
      intro i _
      dsimp only [f]
      split
      · rename_i h
        have e := hb (Nat.zero_le i)
        rw [b0] at e
        have j : a (k+n-i) ≤ a k := ha (by omega)
        have l := mul_le_mul_of_nonneg_right e (pa (k+n-i))
        have g := mul_nonneg (pb n) (pa (k+n-i))
        linarith
      · rename_i h
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (hb (by omega)) (pa _)
    unfold f at cmp
    rw [sum_add_distrib,← mul_sum] at cmp
    have e : (∑ i ∈ range (k+n+1), a (k+n-i)) = ∑ i ∈ range (k+n+1), a i :=
      sum_range_reflect a (k+n+1)
    have u : (range (k+n+1)).filter (fun i => i < n) = range n := by
      ext i; simp; omega
    rw [e,← sum_filter,u,sum_const,card_range,nsmul_eq_mul] at cmp
    exact le_trans cmp (add_le_add_right (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum (range (k+n+1)) (fun i _ => pa i)) (pb n)) _)
  have lim : Tendsto (fun k => b n * (∑' i, a i) + (n : ℝ) * a k) atTop
      (𝓝 (b n * (∑' i, a i))) := by
    simpa using (tendsto_const_nhds (x := b n * (∑' i, a i))).add
      (hs.tendsto_atTop_zero.const_mul (n : ℝ))
  exact ge_of_tendsto lim (Eventually.of_forall step)
#print axioms dualLower
end
end Ant.Kaluza
