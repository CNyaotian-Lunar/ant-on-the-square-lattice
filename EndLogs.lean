import WalkCriterion
namespace Ant.Site
open MeasureTheory Real intervalIntegral
noncomputable section
def scaleAt (l u C a b x : ℝ) := C * (x-l)^a * (u-x)^b
theorem byPowers {l u C a b : ℝ} (hc : 0 < C) {cond : ℚ → ℝ → Prop}
    (h : ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo l u → cond q (scaleAt l u C a b q)) :
    WalkBound l u cond := by
  have left : IntervalIntegrable (fun x => log (x-l)) volume l u := by
    have e : IntervalIntegrable log volume 0 (u-l) := intervalIntegrable_log'
    simpa using e.comp_sub_right l
  have right : IntervalIntegrable (fun x => log (u-x)) volume l u := by
    have e : IntervalIntegrable log volume (u-l) 0 := intervalIntegrable_log'
    simpa using e.comp_sub_left u
  have cl : ContinuousOn (fun x => log (x-l)) (Set.Ioo l u) :=
    (continuous_id.sub continuous_const).continuousOn.log (fun x hx => (sub_pos.mpr hx.1).ne')
  have cr : ContinuousOn (fun x => log (u-x)) (Set.Ioo l u) :=
    (continuous_const.sub continuous_id).continuousOn.log (fun x hx => (sub_pos.mpr hx.2).ne')
  refine ⟨fun x => -(log C + a * log (x-l) + b * log (u-x)),
    ((continuousOn_const.add (continuousOn_const.mul cl)).add (continuousOn_const.mul cr)).neg,
    ((intervalIntegrable_const.add (left.const_mul a)).add (right.const_mul b)).neg,?_⟩
  intro q hq
  have lp := sub_pos.mpr hq.1
  have rp := sub_pos.mpr hq.2
  have t := mul_pos hc (rpow_pos_of_pos lp a)
  have d := rpow_pos_of_pos rp b
  refine ⟨_,mul_pos t d,h q hq,?_⟩
  rw [log_mul t.ne' d.ne', log_mul hc.ne' (rpow_pos_of_pos lp a).ne',
      log_rpow lp,log_rpow rp]
#print axioms byPowers
end
end Ant.Site
