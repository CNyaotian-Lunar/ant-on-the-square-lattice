import DarkSeed
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
theorem strictPC : 0 < pc := by
  let s := block origin 1
  have sub : {u | band true origin 1 (config critMark u)} ⊆
      ⋃ y ∈ s, allOn critMark {y} := by
    rintro u ⟨y,m,z,t,_⟩
    have e := t.rev.last
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨m,by simpa [allOn,Set.pi,config] using e⟩⟩
  have k := ((seedPos.trans_le (bandCritical (by decide : 0 < 1))).trans_le
    (measureReal_mono sub (measure_ne_top _ _))).trans_le (measureReal_biUnion_finset_le _ _)
  simp only [probOn,card_singleton,pow_one,sum_const,nsmul_eq_mul] at k
  exact pos_of_mul_pos_right k (by positivity)
theorem darkCritical {n : ℕ} (hn : 0 < n) :
    seedVal ≤ prob critMark (band false origin n) := by
  by_contra! d
  obtain ⟨F,t,g,_⟩ := profile (bandLocal false origin hn)
  have u : F pc = prob critMark (band false origin n) := t critMark
  obtain ⟨δ,a,m⟩ := Metric.continuousWithinAt_iff.mp (g pc critMark.property)
    (seedVal-F pc) (sub_pos.mpr (u.trans_lt d))
  obtain ⟨q,l,r⟩ := exists_between (max_lt strictPC (show pc-δ < pc by linarith))
  have v := (max_lt_iff.mp l).1
  let p : unitInterval := ⟨q,v.le,r.le.trans pcSpec.2.1⟩
  have k := m (show q ∈ Set.Icc (0:ℝ) 1 from p.property) (by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr r)]
    linarith [(max_lt_iff.mp l).2])
  rw [Real.dist_eq] at k
  have z : prob p (band false origin n) ≤ seedVal := by
    rw [← t p]
    change F q ≤ seedVal
    linarith [(abs_lt.mp k).2]
  exact (pcSpec.2.2.1 q v.le r).not_gt (darkSeed (p := p) v hn z)
#print axioms darkCritical
end
end Ant.Site
