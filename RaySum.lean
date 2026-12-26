import RayTail
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem unionCost (U : ℕ → Set Marks) (v : ℕ → ℝ) {S : ℝ} (h : HasSum v S)
    (a : ∀ j, law.real (U j) ≤ v j) : law.real (⋃ j, U j) ≤ S := by
  have pos (j) : 0 ≤ v j := measureReal_nonneg.trans (a j)
  have e : law (⋃ j, U j) ≤ ENNReal.ofReal S := by
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg pos h.summable]
    apply (measure_iUnion_le _).trans
    apply ENNReal.tsum_le_tsum
    intro j
    simpa [Measure.real,measure_ne_top] using ENNReal.ofReal_le_ofReal (a j)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top e).trans_eq
    (ENNReal.toReal_ofReal (by rw [← h.tsum_eq]; exact tsum_nonneg pos))
theorem raySum {p : unitInterval} {n : ℕ} (hn : 0 < n)
    (h : prob p (band false origin n) ≤ seedVal) (s : Finset Point) :
    law.real (⋃ j : ℕ, rayBad p s (20^j*n)) ≤ prob p (litSet s)/2 := by
  have a : 0 ≤ prob p (litSet s) := measureReal_nonneg
  have t := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/1600)
    (by norm_num : (1:ℝ)/1600 < 1)).mul_left (80 * prob p (litSet s) * seedVal)
  apply (unionCost _ _ t ?_).trans
  · unfold seedVal
    linarith
  · intro j
    apply (rayOne p s (show 0 < 20^j*n by positivity)).trans
    have k := mul_le_mul_of_nonneg_left (bandIter hn h j) a
    linarith only [k]
#print axioms raySum
end
end Ant.Site
