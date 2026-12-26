import OverlapProb
namespace Ant.Site
open MeasureTheory Ant.BV
noncomputable section
theorem overlapUniform {b : Bool} {k r t h : ℕ}
    (a : UniformCross b (k+r) h) (c : UniformCross b (r+t) h) (d : UniformCross b h r) :
    UniformCross b (k+r+t) h := by
  obtain ⟨A,ha,u⟩ := a
  obtain ⟨B,hb,v⟩ := c
  obtain ⟨C,hc,w⟩ := d
  refine ⟨A*B*C,by positivity,?_⟩
  intro n hn
  have l := mul_le_mul (mul_le_mul (u n hn) (v n hn) hb.le measureReal_nonneg)
    (w n hn) hc.le (mul_nonneg measureReal_nonneg measureReal_nonneg)
  simp only [Nat.add_mul] at l ⊢
  exact l.trans (overlapProb _ _ _ _ _ _)
theorem uniformTrim {b : Bool} {k t h : ℕ} (a : UniformCross b k h) (l : t ≤ k) :
    UniformCross b t h := by
  obtain ⟨c,p,r⟩ := a
  refine ⟨c,p,?_⟩
  intro n hn
  exact (r n hn).trans (measureReal_mono (fun _ e => trimRight (Nat.mul_le_mul_right n l) e)
    (measure_ne_top _ _))
theorem stretch {b : Bool} (a : UniformCross b 2 1) (k : ℕ) :
    UniformCross b (k+2) 1 := by
  induction k with
  | zero => exact a
  | succ k ih =>
    exact overlapUniform (k := k+1) (r := 1) (t := 1) ih a (uniformTrim a (by decide))
theorem byDoubleAspect (h : ∀ b, UniformCross b 1 6 → UniformCross b 2 1) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byAspect (fun b a => stretch (h b a) 4)
#print axioms byDoubleAspect
end
end Ant.Site
