import AxisBox
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem trimRight {w h m : ℕ} (a : m ≤ w) {ω : Env} {b : Bool} (t : axisCross b w h ω) :
    axisCross b m h ω := by
  obtain ⟨u,v,l,r,s⟩ := t
  suffices k : axisCross b m h ω ∨
      (v.1 < m ∧ trail b (mask (axisBox m h) b ω) u v) from k.resolve_right (by intro e; omega)
  clear r
  have e (i : Point) (d : i.1 ≤ m) (q : mask (axisBox w h) b ω i = b) :
      mask (axisBox m h) b ω i = b := by
    have f : i ∈ axisBox w h := by
      by_contra n; cases b <;> simp [mask,n] at q
    have g : i ∈ axisBox m h := by simp [axisBox] at f ⊢; exact ⟨⟨f.1.1,d⟩,f.2⟩
    simpa [mask,f,g] using q
  induction s with
  | start d =>
    by_cases z : u.1 = m
    · exact .inl ⟨u,u,l,z,.start (e u z.le d)⟩
    exact .inr ⟨by omega,.start (e u (by omega) d)⟩
  | @more i j _ q d ih =>
    rcases ih with z|⟨z,k⟩
    · exact .inl z
    have p := linkNear q
    unfold near at p
    have g := k.more q (e j (by omega) d)
    by_cases c : j.1 = m
    · exact .inl ⟨u,j,l,c,g⟩
    exact .inr ⟨by omega,g⟩
theorem shortToEasy (p : unitInterval) (x : Point) {n : ℕ} (hn : 0 < n) (f : Face) (b : Bool) :
    prob p (shortCross x n f b) ≤ prob p (axisCross b n (6*n)) := by
  let T := fun y => slide (-(n:ℤ)-1,3*(n:ℤ)) (chart x f y)
  have j : Function.Injective T := by
    intro u v e
    apply chartInj x f
    simpa [T,slide,Prod.ext_iff] using e
  apply mapBound (shortLocal x n f b) j
  rintro ω ⟨u,v,l,r,t⟩
  apply trimRight (w := 2*n-1) (by omega)
  refine ⟨T u,T v,by simp [T,slide,chart,l],?_,trailMap ?_ ?_ t⟩
  · simp only [T,slide,chart,r]; omega
  · intro i k h
    simpa [T,link,near,adj,slide] using chartStep x f h
  · intro i a
    simp only [strip,mem_filter,inBlock,near] at a
    simp only [T,slide,chart,axisBox,mem_product,mem_Icc]
    cases f <;> simp only [side,along] at * <;> omega
#print axioms shortToEasy
end
end Ant.Site
