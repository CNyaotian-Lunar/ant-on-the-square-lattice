import RowSeed
namespace Ant.Site
open MeasureTheory Ant.BV
noncomputable section
theorem litAxis {b : Bool} {ω : Env} {w h : ℕ} (a : ∀ i ∈ axisBox w h, ω i = b) :
    axisCross b w h ω := by
  have step (i : ℕ) (hi : i ≤ w) : mask (axisBox w h) b ω (i,0) = b := by
    have e : ((i:ℤ),0) ∈ axisBox w h := by simp [axisBox,hi]
    simp [mask,e,a _ e]
  have t (i : ℕ) (hi : i ≤ w) : trail b (mask (axisBox w h) b ω) (0,0) (i,0) := by
    induction i with
    | zero => simpa using (trail.start (step 0 (by omega)))
    | succ i ih =>
      exact (ih (by omega)).more (by cases b <;> simp [link,adj,near]) (step _ hi)
  exact ⟨_,_,rfl,rfl,t w le_rfl⟩
theorem eventualUniform {b : Bool} {w h N : ℕ} {c : ℝ} (p : 0 < c)
    (a : ∀ n : ℕ, N ≤ n → c ≤ prob critMark (axisCross b (w*n) (h*n))) :
    UniformCross b w h := by
  obtain ⟨d,l,t⟩ := allLikely b (axisBox (w*N) (h*N))
  refine ⟨min c d,lt_min p l,?_⟩
  intro n _
  rcases le_total N n with k|k
  · exact (min_le_left _ _).trans (a n k)
  apply (min_le_right _ _).trans
  apply t.bound.trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u e
  apply litAxis
  intro i m
  apply e i
  have r := Nat.mul_le_mul_left w k
  have s := Nat.mul_le_mul_left h k
  simp only [axisBox,Finset.mem_product,Finset.mem_Icc] at m ⊢
  omega
theorem stretch17 {b : Bool} (a : UniformCross b 18 17) (j : ℕ) :
    UniformCross b (j+18) 17 := by
  induction j with
  | zero => exact a
  | succ j ih =>
    have t := overlapUniform (k := j+1) (r := 17) (t := 1) ih a (uniformTrim a (by decide))
    exact t
theorem hard17 {b : Bool} (a : UniformCross b 18 17) : UniformCross b 2 1 := by
  obtain ⟨c,p,t⟩ := stretch17 a 50
  apply eventualUniform (N := 17) p
  intro n hn
  apply (t (n/17) (by omega)).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u e
  exact growHeight (by omega) (trimRight (by omega) e)
theorem byFirstStretch (a : ∀ b, UniformCross b 16 17 → UniformCross b 17 18 →
    UniformCross b 18 17) : HasSum series pc ∧ Summable (fun n => |series n|) :=
  byDoubleAspect fun b _ => hard17 (a b (nearSquare b 16 (by decide)) (nearSquare b 17 (by decide)))
#print axioms byFirstStretch
end
end Ant.Site
