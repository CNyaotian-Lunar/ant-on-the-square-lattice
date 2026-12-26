import GridExclude
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
theorem eastLow (a : west B b P i) (d : i.1 = B.r)
    (c : bottom B b P j) (e : j.1 = B.r) : j.2 < i.2 := by
  obtain ⟨x,m,t⟩ := a
  exact eastOrder (B := B) (westPath t m) (wetPath c) (fun _ z q => z.2 q.2)
    (fun _ z => z.1) (fun _ z => z.1) m d rfl e
theorem dryTop (a : west B b P i) (d : i.1 = B.r) (e : j.2 = B.t) :
    ¬ bottom B b P j := by
  intro c
  obtain ⟨x,m,t⟩ := a
  apply ban (westPath t m) (wetPath c) (fun _ z q => z.2 q.2)
  · intro z u; rw [e]; exact u.1.2.2
  · intro z u; rw [m,d]; exact ⟨u.1.1,u.1.2.1⟩
theorem eastWet (w : Inner A B) (g : Ground B P) (u : inside A j) (e : j.1 = B.r)
    (h : bottom B b P j) : inlet A B b P j := by
  let z : Point := (j.1,A.d)
  have a : inside A z := by simp only [inside,z] at *; omega
  have t : inlet A B b P z := wet a rfl
    (fun _ v l => wet (w.sub _ v) (l.trans w.base) (grounded g b))
  have d : Path (!b) (fun i => inside A i ∧ ¬ west B b P i) z j := by
    change Path _ _ _ (j.1,j.2)
    apply along _ (fun y => (j.1,y)) _ _ u.2.2.1
    · intro y k l
      exact ⟨by simp only [inside] at u ⊢; omega,fun r => l.not_gt (eastLow r e h e)⟩
    · intro y; simp [adj]
  have q : ∀ i, Path (!b) (fun i => inside A i ∧ ¬ west B b P i) z i → inlet A B b P i := by
    intro i p
    induction p with
    | start => exact t
    | more _ r v ih => exact ih.more r ⟨v.1,ih.last.2.more r ⟨w.sub _ v.1,v.2⟩⟩
  exact q j d
theorem eastClear (w : Inner A B) (u : beach A B b P i) (d : i.1 = B.r)
    (j : Point) (e : j.1 = B.r) (a : i.2 ≤ j.2) : ¬ bottom B b P j :=
  fun t => a.not_gt (eastLow (coast (beachSub w u)) d t e)
#print axioms eastClear
end
end Ant.Site.Grid
