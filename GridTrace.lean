import GridStep
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
abbrev Path (b : Bool) (P : Point → Prop) := traceOn P (link b)
theorem first (h : Path b P i j) : P i := by
  induction h with
  | start h => exact h
  | more _ _ _ ih => exact ih
theorem reverse (h : Path b P i j) : Path b P j i := by
  induction h with
  | start h => exact .start h
  | more _ u t ih => exact ih.pre t (linkRev u)
theorem lift (h : Path b P i j) (a : ∀ z, P z → Q z) : Path b Q i j := by
  induction h with
  | start h => exact .start (a _ h)
  | more _ u t ih => exact ih.more u (a _ t)
theorem valPath (h : Path b P i j) (a : ∀ x y, P x → P y → link b x y → f x = f y) :
    f i = f j := by
  induction h with
  | start => rfl
  | more t u v ih => exact ih.trans (a _ _ t.last v u)
theorem onSide (l : labels B b C f) (h : Path b P i j)
    (m : ∀ z, P z → inside B z ∧ ¬ C z) : V B C f i = V B C f j :=
  valPath h (fun _ _ a d => level l (m _ a).1 (m _ d).1 (m _ a).2 (m _ d).2)
theorem inSide (l : labels B b C f) (h : Path (!b) P i j)
    (m : ∀ z, P z → inside B z ∧ C z) : V B C f i - f i = V B C f j - f j := by
  apply valPath (f := fun z => V B C f z - f z) h
  intro x y a d e
  have z := jump l (m _ a).1 (m _ d).1 (m _ a).2 e
  omega
theorem rimJoin (h : Path b (fun z => inside B z ∧ ¬ C z) i j)
    (u : rim B b C i) (v : rim B b C j)
    (r : ∀ x y, inside B x → inside B y → C x → C y →
      Path (!b) (fun z => inside B z ∧ C z) x y) :
    Path b (rim B b C) i j := by
  let A := Path b (rim B b C) i
  let w := fun z => if A z then (1:ℤ) else 0
  have l : labels B b C w := by
    intro x y a d e
    have m : A x ↔ A y := ⟨fun t => t.more e d,fun t => t.more (linkRev e) a⟩
    simp only [w,m]
  have z := onSide l h (fun _ a => a)
  have p : A i := .start u
  obtain ⟨x,a,c,e⟩ := u.2.2
  obtain ⟨y,d,g,t⟩ := v.2.2
  have k := inSide l (r x y a d c g) (fun _ m => m)
  have m := jump l a u.1 c e
  have n := jump l d v.1 g t
  have q : w i = w j := by omega
  by_contra f
  have s : ¬ A j := f
  simp [w,p,s] at q
#print axioms rimJoin
end
end Ant.Site.Grid
