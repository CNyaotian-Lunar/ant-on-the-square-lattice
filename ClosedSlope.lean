import EventSlope
namespace Ant.Site
open MeasureTheory Real
noncomputable section
theorem closedSlope {P : Env → Prop} {s : Finset Point} (h : localEvent P s)
    (K : ℝ) (z : ∀ r : unitInterval, pc < r.val → r.val < 1 →
      K * prob r P * (r.val * (1-r.val)) ≤ -gain r P s)
    (p : unitInterval) (hp : pc < p.val) (lt : p.val < 1) :
    prob p P ≤ exp (-(K * (p.val-pc))) := by
  obtain ⟨F,e,c,t⟩ := profile h
  let G := fun x => F (-x)
  have g : ContinuousOn G (Set.Icc (-p.val) (-pc)) :=
    c.comp continuous_id.neg.continuousOn
      (fun x hx => ⟨by change 0 ≤ -x; linarith [hx.2,pcSpec.1],
        by change -x ≤ 1; linarith [hx.1]⟩)
  rw [← e p,show F p.val = G (-p.val) by simp [G],
      show p.val-pc = -pc - -p.val by ring]
  apply expBound (neg_lt_neg hp) g
  · unfold G
    rw [neg_neg]
    exact (e ⟨pc,pcSpec.1,pcSpec.2.1⟩).trans_le (probLe _ _)
  intro x hx
  have a : pc < -x := by linarith [hx.2]
  have b : -x < 1 := by linarith [hx.1]
  let r : unitInterval := ⟨-x,pcSpec.1.trans a.le,b.le⟩
  obtain ⟨d,v,w⟩ := t r
  refine ⟨-d,?_,?_⟩
  · have j : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id' x).neg
    have u : HasDerivAt F d (-x) := v
    simpa only [mul_neg_one] using u.comp x j
  · change K * F r.val ≤ -d
    rw [e]
    apply le_of_mul_le_mul_right _ (mul_pos (pcSpec.1.trans_lt a) (sub_pos.mpr b))
    apply (z r a b).trans
    rw [← w]
    change -(r.val * (1-r.val)*d) ≤ -d * (r.val*(1-r.val))
    exact le_of_eq (by ring)
#print axioms closedSlope
end
end Ant.Site
