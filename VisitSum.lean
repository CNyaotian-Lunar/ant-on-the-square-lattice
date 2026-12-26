import VisitBound
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem bandSum (N m d : ℕ) (r : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (one : ∀ k, r k ≤ 1) (far : ∀ k, m+d ≤ k ∨ k+d ≤ m → r k ≤ c) :
    ∑ k ∈ range N, r k ≤ 2*(d:ℝ) + N*c := by
  let t := Ico (m-d) (m+d)
  calc
    _ ≤ ∑ k ∈ range N, ((if k ∈ t then (1:ℝ) else 0) + c) := by
      apply sum_le_sum
      intro k _
      split
      · exact (one k).trans (le_add_of_nonneg_right hc)
      · rename_i a
        rw [zero_add]
        simp only [t,mem_Ico] at a
        exact far k (by omega)
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,card_range]
      apply add_le_add_right
      have u : ((range N).filter (· ∈ t)).card ≤ 2*d := by
        apply (card_le_card (show (range N).filter (· ∈ t) ⊆ t from fun _ e => (mem_filter.mp e).2)).trans
        rw [show t = Ico (m-d) (m+d) from rfl,Nat.card_Ico]
        omega
      exact_mod_cast u
theorem visitSum {s : Finset Point} {b : Bool} {x i : Point} (N d : ℕ)
    {p q : unitInterval} (h : massB p b ≤ massB q b) (hi : i ∈ s) (a : 0 < massB q b) :
    ∑ k ∈ range N, prob p (visits s b x k i) ≤
      2*(d:ℝ) + N*(prob q (spans b i d) / massB q b) := by
  apply bandSum N (radius x i) d _ _ (div_nonneg measureReal_nonneg a.le) (fun _ => probLe _ _)
  intro k g
  rw [le_div_iff₀ a,mul_comm]
  exact visitBound h hi g
#print axioms visitSum
end
end Ant.Site
