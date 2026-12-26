import SlopeIntegral
import RatioStep
namespace Ant.Kaluza
open Finset MeasureTheory
noncomputable section
variable {a : ℕ → ℝ} {r : ℕ → ℚ}
theorem termRule (norm : a 0 = 1) (ma : Moments a)
    (diff : ∀ i, (r i : ℝ) = a i - a (i+1)) (n : ℕ) :
    0 ≤ term r n ∧ term r (n+1) ≤ term r n := by
  rw [← intSlope,← intSlope]
  have h {t : ℝ} := slopeRule (t := t) norm ma.pos ma.dec ma.ratio diff
  constructor
  · have e := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
      (f := fun _ : ℝ => (0:ℝ)) (g := slope r n) zero_le_one
      (continuous_const.intervalIntegrable _ _) ((contSlope r n).intervalIntegrable _ _)
      (fun t ht => (h ht.1 ht.2 n).1)
    simpa using e
  · exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      ((contSlope r (n+1)).intervalIntegrable _ _) ((contSlope r n).intervalIntegrable _ _)
      (fun t ht => (h ht.1 ht.2 n).2)

theorem termBound (norm : a 0 = 1) (ma : Moments a)
    (diff : ∀ i, (r i : ℝ) = a i - a (i+1)) (n : ℕ)
    {m : ℝ} (hm : 0 < m) (low : m ≤ a n) :
    (∑ i ∈ range n, term r i) ≤ -Real.log m := by
  have den (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < 1-t+t*m := by
    rcases ht.1.eq_or_lt with e|p
    · simp [← e]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos p hm)
  have cont : ContinuousOn (fun t : ℝ => (1-m)/(1-t+t*m)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div ((continuous_const.sub continuous_id).add
      (continuous_id.mul continuous_const)).continuousOn (fun t ht => (den t ht).ne')
  simp only [← intSlope]
  rw [← intervalIntegral.integral_finset_sum (f := slope r) (fun i _ =>
    (contSlope r i).intervalIntegrable _ _), ← logBoundInt m hm]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((continuous_finset_sum _ (fun i _ => contSlope r i)).intervalIntegrable _ _)
    (cont.intervalIntegrable) (fun t ht => bound norm ma.dec diff ht.1 n low
      (den t ⟨ht.1.le,ht.2.le⟩))
#print axioms termRule
#print axioms termBound
end
end Ant.Kaluza
