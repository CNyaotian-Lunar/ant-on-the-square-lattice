import Shore
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
def viewed (B : Box) (b : Bool) (P : Point → Prop) (i : Point) :=
  bottom B b P i ∨ shore B b P i
theorem stable (g : Ground B P) (e : ∀ z, viewed B b P z → (P z ↔ Q z)) :
    bottom B b P = bottom B b Q := by
  have p (z) (h : west B b Q z) : ¬ bottom B b P z := by
    obtain ⟨x,a,t⟩ := h
    induction t with
    | start u =>
      intro c
      exact c.last.2 ⟨_,a,.start ⟨u.1,(e _ (.inl c)).mpr u.2⟩⟩
    | more t l u ih =>
      intro c
      exact noExit c t.last.1 ((e _ (.inl c)).mpr u.2) (linkRev l) ih
  have q (z) (h : shore B b P z) : west B b Q z := by
    obtain ⟨x,a,t⟩ := coastPath g h
    exact ⟨_,a,lift t (fun i m => ⟨m.1,(e i (.inr m)).mp (coastMark m)⟩)⟩
  funext z
  apply propext
  constructor
  · intro h
    exact lift (wetPath h) (fun i u => ⟨u.1,fun r => p i r u.2⟩)
  · intro h
    unfold bottom pool at h
    induction h with
    | start u => exact wet u.1 rfl (grounded g b)
    | @more i j t l u ih =>
      by_contra a
      exact u.2 (q j ⟨u.1,a,i,t.last.1,ih,l⟩)
theorem stableView (g : Ground B P) (e : ∀ z, viewed B b P z → (P z ↔ Q z)) :
    viewed B b P = viewed B b Q := by
  change (fun z => bottom B b P z ∨ rim B b (bottom B b P) z) =
    (fun z => bottom B b Q z ∨ rim B b (bottom B b Q) z)
  rw [stable g e]
#print axioms stableView
end
end Ant.Site.Grid
