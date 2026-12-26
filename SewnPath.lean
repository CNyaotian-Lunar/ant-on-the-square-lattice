import DryRoute
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
theorem sandWithin (η : Env) (h : sand n b ω i) :
    within (wide n) b (sewn n b ω η) i :=
  ⟨spanMem.mpr (sandSpan h),shoreSewn (beachSub (inner n) h) η⟩
theorem climb {z : Point} (h : sand n b ω i) (e : i.1 = 16*n)
    (t : Path b (fresh n b ω η) k j) (d : j.2 = 17*n)
    (u : sand n b ω z) (a : z = k ∨ link b z k) (m : k.1 ≤ 16*n) :
    Path b (within (wide n) b (sewn n b ω η)) i j := by
  have p := sandReach h e t d u (by rwa [foldLeft m])
  have r := toRoof h e (spanMem.mp t.last.1.1) d (sandSpan h)
  have c : within (wide n) b (sewn n b ω η) j := (freshEither t.last).resolve_left
    (fun g => topClear h e d g.1)
  apply detour (D := lag n b ω) (B := spanBox n) _ (sandWithin η h) c
  · have q : Path b (fun x => inside (spanBox n) x ∧
        (lag n b ω x ∨ within (wide n) b (sewn n b ω η) x)) k j :=
      lift t (fun _ y => ⟨spanMem.mp y.1.1,freshEither y⟩)
    apply traceJoin (lift p (Q := fun x => inside (spanBox n) x ∧
        (lag n b ω x ∨ within (wide n) b (sewn n b ω η) x))
      (fun _ y => ⟨sandSpan y,.inr (sandWithin η y)⟩))
    rcases a with rfl|l
    · exact q
    · exact q.pre ⟨sandSpan u,.inr (sandWithin η u)⟩ l
  · exact lift r (fun _ y => ⟨y.1,fun w => y.2 w.1⟩)
  · exact fun _ y => ⟨spanMem.mpr y.1,shoreSewn (lagRim y) η⟩
theorem clipEast (h : Path b P i j) (r : ℤ) (e : i.1 ≤ r) :
    ∃ z : Point, (z.1 = r ∨ z = j) ∧ Path b (fun x => P x ∧ x.1 ≤ r) i z := by
  induction h with
  | start u => exact ⟨_,.inr rfl,.start ⟨u,e⟩⟩
  | @more u v _ l t ih =>
    obtain ⟨z,q,p⟩ := ih
    rcases q with a|rfl
    · exact ⟨_,.inl a,p⟩
    by_cases d : v.1 ≤ r
    · exact ⟨_,.inr rfl,p.more l ⟨t,d⟩⟩
    have m := linkNear l
    have c := p.last.2
    exact ⟨_,.inl (by unfold near at m; omega),p⟩
#print axioms climb
end
end Ant.Site.Grid
