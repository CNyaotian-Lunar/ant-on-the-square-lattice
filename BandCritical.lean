import BandSeed
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem bandAbove (p : unitInterval) (h : pc < p.val) {n : ℕ} (hn : 0 < n) :
    seedVal < prob p (band true origin n) := by
  by_contra! d
  exact (not_lt.mpr (seedTheta hn d)) (pcSpec.2.2.2 p.val h p.property.2)
set_option maxHeartbeats 800000 in
theorem bandCritical {n : ℕ} (hn : 0 < n) :
    seedVal ≤ prob critMark (band true origin n) := by
  by_contra! d
  have hi : pc < 1 := by
    apply lt_of_le_of_ne pcSpec.2.1
    intro e
    have w : theta pc ≤ 0 := seedTheta (p := critMark) hn d.le
    rw [e,oneTheta] at w
    norm_num at w
  obtain ⟨F,t,g,_⟩ := profile (bandLocal true origin hn)
  have u : F pc = prob critMark (band true origin n) := t critMark
  obtain ⟨δ,a,m⟩ := Metric.continuousWithinAt_iff.mp (g pc critMark.property)
    (seedVal-F pc) (sub_pos.mpr (u.trans_lt d))
  obtain ⟨q,l,r⟩ := exists_between (lt_min hi (show pc < pc+δ by linarith))
  have v : q ≤ 1 := (lt_min_iff.mp r).1.le
  let p : unitInterval := ⟨q,pcSpec.1.trans l.le,v⟩
  have k := m (show q ∈ Set.Icc (0:ℝ) 1 from p.property) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr l)]
    linarith [(lt_min_iff.mp r).2])
  rw [Real.dist_eq] at k
  have z : seedVal < F q := (bandAbove p l hn).trans_eq (t p).symm
  linarith [(abs_lt.mp k).2]
#print axioms bandCritical
end
end Ant.Site
