import ShoreStable
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
structure Inner (A B : Box) : Prop where
  sub : ∀ i, inside A i → inside B i
  base : A.d = B.d
  east : A.r = B.r
  high : A.t = B.t
abbrev inlet (A B : Box) (b : Bool) (P : Point → Prop) := pool A b (bottom B b P)
abbrev beach (A B : Box) (b : Bool) (P : Point → Prop) := bank A b (bottom B b P)
theorem beachSub (w : Inner A B) (h : beach A B b P i) : shore B b P i := by
  obtain ⟨z,v,t,l⟩ := h.2.2
  exact ⟨w.sub i h.1,fun c => h.2.1 (t.more l ⟨h.1,c⟩),z,w.sub z v,t.last.2,l⟩
theorem reachWest (w : Inner A B) (h : Path b (fun z => inside A z ∧ P z) i j)
    (a : west B b P i) : Path b (fun z => inside A z ∧ ¬ inlet A B b P z) i j := by
  suffices Path b (fun z => inside A z ∧ west B b P z) i j from
    lift this (fun z m => ⟨m.1,fun t => t.last.2.last.2 m.2⟩)
  induction h with
  | start u => exact .start ⟨u.1,a⟩
  | more _ l e ih =>
    obtain ⟨x,s,t⟩ := ih.last.2
    exact ih.more l ⟨e.1,x,s,t.more l ⟨w.sub _ e.1,e.2⟩⟩
theorem lowBeach (w : Inner A B) (g : Ground B P)
    (h : Path b (fun z => inside A z ∧ P z) i j) (a : west B b P i) :
    ∃ x y : Point, x.1 = i.1 ∧ x.2 ≤ i.2 ∧ y.1 = j.1 ∧
      (∃ z, z.1 = B.l ∧ Path b (shore B b P) z x) ∧ Path b (beach A B b P) x y := by
  have f : ∀ z, inside A z → z.2 = A.d → bottom B b P z :=
    fun z u d => wet (w.sub z u) (d.trans w.base) (grounded g b)
  have r := reachWest w h a
  obtain ⟨x,s,t,m,q⟩ := slide b (first r).1 (first r).2 f
  obtain ⟨y,l,_,n,p⟩ := slide b r.last.1 r.last.2 f
  exact ⟨x,y,s,t,l,coastPath g (beachSub w m),
    bankJoin (traceJoin (traceJoin q r) (reverse p)) m n⟩
#print axioms lowBeach
end
end Ant.Site.Grid
