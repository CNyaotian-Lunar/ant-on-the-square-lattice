import SquareMean
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
def strongBox (p : unitInterval) (N : ℕ) (δ : ℝ) :=
  {u : Marks | robust N (config p u) δ}

theorem robustMean (q : ℚ) (p : unitInterval) (hp : (q:ℝ) = p.val)
    (N n : ℕ) (big : 4*n+2 ≤ N) (δ : ℝ) (hd : 0 ≤ δ)
    (s : Set Marks) (hs : MeasurableSet s) (sub : s ⊆ strongBox p N δ)
    (h : 1/2 ≤ law.real s) :
    (8^n:ℝ)^2 * (δ^2/16) ≤ (energyQ q (drift n) (8^n) : ℝ) := by
  let A := (δ * 8^n / 2)^2 * (N:ℝ)^2
  have step : s.indicator (fun _ => A) ≤ fun u => squareE N n (config p u) := by
    intro u
    by_cases z : u ∈ s
    · rw [Set.indicator_of_mem z]
      exact coarea N n _ δ hd big (sub z)
    · rw [Set.indicator_of_notMem z]
      apply sum_nonneg
      intro i _
      exact Int.cast_nonneg.mpr ((sq_nonneg _).trans (widthSq _ _ _))
  have t := squareMean q p hp N n
  have u := integral_mono ((integrable_const A).indicator hs) t.1 step
  rw [t.2,integral_indicator hs,setIntegral_const,smul_eq_mul] at u
  have v := (mul_le_mul_of_nonneg_right h (by unfold A; positivity : 0 ≤ A)).trans u
  have pn : 0 < N := by omega
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ)^2)
  unfold A at v
  linarith
#print axioms robustMean
end
end Ant.Site
