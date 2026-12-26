import RankOne
import DualTail
namespace Ant.Kaluza
open Finset Ant.Compression
noncomputable section
variable {V : Type} {B : V → V → ℝ} {A : V → V}

theorem invariantLower (h : PositiveStep B A) (v w : V) (hw : A w = w)
    (n : ℕ) : B w v * B w v ≤ B w w * momentsOf B A v n := by
  have eq (k : ℕ) : B w (powApply A v k) = B w v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [powApply, ← h.sym, hw, ih]
  have c := h.cs w (powApply A v n)
  rw [eq,forms B A h] at c
  have hn := (h.pos w).trans (h.le w)
  exact c.trans (mul_le_mul_of_nonneg_left ((opMoments B A h v).dec (by omega)) hn)

theorem gradientLower (h : PositiveStep B A) (v : V)
    {a b : ℕ → ℝ} (ma : Moments a) (mb : Moments b) (b0 : b 0 = 1)
    (conv : ∀ k, (∑ i ∈ range (k+1), b i * a (k-i)) = 1)
    (c : ℝ) (hc : 0 ≤ c)
    (eq : ∀ i, a i = c * (momentsOf B A v i - momentsOf B A v (i+1)))
    (n : ℕ) : 1 ≤ b n * (c * B v v) := by
  have ub (k : ℕ) : ∑ i ∈ range k, a i ≤ c * B v v := by
    simp only [eq, ← mul_sum, sum_range_sub' ]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ ((opMoments B A h v).pos k)) hc
  have hs := summable_of_sum_range_le ma.pos ub
  exact (dualLower ma.dec mb.dec b0 ma.pos mb.pos conv hs n).trans
    (mul_le_mul_of_nonneg_left (le_of_tendsto hs.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall ub)) (mb.pos n))
#print axioms invariantLower
#print axioms gradientLower
end
end Ant.Kaluza
