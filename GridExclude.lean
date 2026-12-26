import InnerBank
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
def flip (z : Point) : Point := (z.2,z.1)
theorem flipPath (h : Path b P i j) : Path b (fun z => P (flip z)) (flip i) (flip j) := by
  induction h with
  | start u => exact .start u
  | more _ e t ih => exact ih.more (by cases b <;> simp [link,flip,adj,near,add_comm] at * <;> omega) t
theorem ban {x y : Point} (h : Path b P i j) (k : Path (!b) Q x y)
    (s : ∀ z, P z → Q z → False)
    (u : ∀ z, P z → x.2 ≤ z.2 ∧ z.2 ≤ y.2)
    (v : ∀ z, Q z → i.1 ≤ z.1 ∧ z.1 ≤ j.1) : False := by
  cases b
  · exact fluxExclude k h (by rintro a _ e d rfl; exact s a d e) v u
  · apply fluxExclude (flipPath h) (flipPath k)
    · rintro a _ e d rfl; exact s _ e d
    · exact fun z e => u (flip z) e
    · exact fun z e => v (flip z) e
theorem eastOrder {x y : Point} (h : Path b P i j) (k : Path (!b) Q x y)
    (s : ∀ z, P z → Q z → False)
    (u : ∀ z, P z → inside B z) (v : ∀ z, Q z → inside B z)
    (a : i.1 = B.l) (d : j.1 = B.r) (e : x.2 = B.d) (m : y.1 = B.r) : y.2 < j.2 := by
  by_contra! r
  have g : j.2 < y.2 := lt_of_le_of_ne r (fun w => s j h.last (by
    rw [show j = y from Prod.ext (d.trans m.symm) w]; exact k.last))
  let A := fun z : Point => P z ∨ z = (B.r+1,j.2)
  let D := fun z : Point => Q z ∨ (z.1 = B.r+1 ∧ y.2 ≤ z.2)
  have p : Path b A i (B.r+1,j.2) := (lift h (Q := A) (fun _ w => .inl w)).more
    (sideLink _ (by simp [adj,d])) (.inr rfl)
  have t : Path (!b) D x (B.r+1,y.2) := (lift k (Q := D) (fun _ w => .inl w)).more
    (sideLink _ (by simp [adj,m])) (.inr ⟨rfl,le_rfl⟩)
  have q : Path (!b) D (B.r+1,y.2) (B.r+1,B.t) :=
    along _ (fun z => (B.r+1,z)) _ _ (v y k.last).2.2.2
      (fun _ z _ => .inr ⟨rfl,z⟩) (by intro z; simp [adj])
  apply ban p (traceJoin t q)
  · rintro z (p'|rfl) (t'|t')
    · exact s z p' t'
    · have := (u z p').2.1; omega
    · have := (v _ t').2.1; simp at this
    · exact g.not_ge t'.2
  · rintro z (z'|rfl)
    · rw [e]; exact (u z z').2.2
    · rw [e]; exact (u j h.last).2.2
  · rintro z (z'|z')
    · have := v z z'; simp only [inside] at this; dsimp; omega
    · have := u j h.last; simp only [inside] at this; dsimp; omega
#print axioms eastOrder
end
end Ant.Site.Grid
