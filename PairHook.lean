import SewnPath
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
theorem finishHook {l x y : Point}
    (c : l.1 = 0) (a : x.1 = 2*n) (d : 2*x.2 ≤ 17*(n:ℤ))
    (p : Path b (coastLine n b ω) l x) (q : Path b (sand n b ω) x y)
    (t : Path b (within (wide n) b (sewn n b ω η)) y j) (v : j.2 = 17*n) :
    upperHook b n (sewn n b ω η) := by
  have g : trail b (mask (axisBox (2*n+16*n) (17*n)) b (sewn n b ω η)) l x := by
    apply toTrail p
    intro z h
    have r := h.1
    have m := (coastMark h).1
    exact ⟨by simp only [axisBox,mem_product,mem_Icc,inside,big] at r ⊢; push_cast; omega,shoreSewn h η⟩
  obtain ⟨z,r,u⟩ := clipEast (traceJoin (lift q (fun _ h => sandWithin η h)) t) (18*n) (by omega)
  have w : trail b (mask (offBox (2*n) (16*n) (17*n)) b (sewn n b ω η)) x z := by
    apply toTrail u
    rintro i ⟨⟨m,e⟩,s⟩
    have k := spanMem.mp m
    refine ⟨?_,e⟩
    simp only [inside,spanBox,offBox,mem_product,mem_Icc] at k ⊢; push_cast; omega
  rcases r with r|rfl
  · exact .inl ⟨l,z,c,by push_cast; omega,g.join (trailExpand w (offSub _ _ _))⟩
  · exact .inr ⟨l,x,z,c,by push_cast; omega,by simp only [if_true]; push_cast; omega,g,w⟩
theorem pairHook (a : lowPort b n ω) (t : upright n b η) :
    upperHook b n (sewn n b ω η) ∨ upperHook b n (sewn n b ω (η ∘ reflectX n)) := by
  obtain ⟨l,x,y,c,g,d,e,p,q⟩ := portWitness a
  obtain ⟨i,j,f,v,s⟩ := t
  have r : ¬ basin n b ω (foldAt n j) := fun m => topClear q.last e
    (j := foldAt n j) v m.last.2
  obtain ⟨k,z,u,h,w⟩ := freshStart (asPath s) f r
  rcases le_total k.1 (16*(n:ℤ)) with m|m
  · rw [foldLeft m] at w
    exact .inl (finishHook c g d p q (climb q.last e u v h w m) v)
  · rw [foldRight m] at w
    exact .inr (finishHook c g d p q (climb q.last e (refFresh u) v h w
      (by simp only [reflectX]; omega)) v)
#print axioms pairHook
end
end Ant.Site.Grid
