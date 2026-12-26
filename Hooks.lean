import OrderedMeet
namespace Ant.Site
open Finset
noncomputable section
def hookAt (b : Bool) (k w h : ℕ) (top : Bool) (m : ℤ) (ω : Env) :=
  axisCross b (k+w) h ω ∨
    ∃ l i j : Point, l.1 = 0 ∧ i.1 = k ∧
      (if top then i.2 ≤ m ∧ j.2 = h else m ≤ i.2 ∧ j.2 = 0) ∧
      trail b (mask (axisBox (k+w) h) b ω) l i ∧ trail b (mask (offBox k w h) b ω) i j
theorem offSub (k w h : ℕ) : offBox k w h ⊆ axisBox (k+w) h := by
  intro i; simp only [offBox,axisBox,mem_product,mem_Icc]; omega
theorem hooksCross {b : Bool} {k w h : ℕ} {m : ℤ} {ω : Env}
    (up : hookAt b k w h true m ω) (dn : hookAt b k w h false m ω)
    (mid : axisCross b w h (ω ∘ shiftBox k)) : axisCross b (k+w) h ω := by
  rcases up with u|⟨l,i,j,a,c,g,t,p⟩
  · exact u
  rcases dn with u|⟨_,d,e,_,f,r,_,q⟩
  · exact u
  simp only [if_true,Bool.false_eq_true,if_false] at g r
  have v := orderedConnect p q (by
    intro z; simp only [offBox,mem_product,mem_Icc]; omega) (by
    intro z; simp only [offBox,mem_product,mem_Icc]; omega) (c.trans f.symm) (g.1.trans r.1)
  have vert := (q.rev.join v.rev).join p
  obtain ⟨x,y,s,z,u⟩ := mid
  have right := shiftTrail u
  have conn := connectTrace vert right (by
    intro z; simp only [offBox,mem_product,mem_Icc,shiftBox]; omega) (by
    intro z; simp only [offBox,mem_product,mem_Icc]; omega) (offSub k w h) (offSub k w h)
  have path := t.join (trailExpand (v.join q) (offSub k w h))
  exact ⟨l,shiftBox k y,a,by simp [shiftBox,z,add_comm],(path.join conn).join
    (trailExpand right (offSub k w h))⟩
#print axioms hooksCross
end
end Ant.Site
