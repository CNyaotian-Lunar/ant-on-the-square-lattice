import EastBank
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
def constantOn (b : Bool) (P : Point → Prop) (f : Point → ℤ) :=
  ∀ i j, P i → P j → link b i j → f i = f j
theorem through (l : constantOn b P f) (r : ∀ z, rim B b C z → P z)
    (a : inside B i) (d : inside B j) (n : link b i j) (u : C i)
    (v : C j ∨ P j) : V B C f j - V B C f i = f j - f i := by
  have h : labels B b C f := fun _ _ x y => l _ _ (r _ x) (r _ y)
  by_cases e : i = j
  · simp [e]
  by_cases k : adj i j
  · exact jump h a d u (sideLink _ k)
  obtain ⟨x,w,s,t⟩ := diagParts a d (linkNear n) e k
  have m := jump h a w u (sideLink _ s)
  by_cases z : C x
  · have := jump h w d z (sideLink _ t); omega
  by_cases y : C j
  · have := jump h d w y (linkRev (sideLink _ t)); omega
  have p := l _ _ (r x ⟨w,z,i,a,u,sideLink _ s⟩) (v.resolve_left y) (sideLink _ t)
  have q := level h w d z y (sideLink _ t)
  omega
theorem detour {D : Point → Prop} (r : ∀ z, rim B b D z → P z)
    (u : P i) (v : P j)
    (h : Path b (fun z => inside B z ∧ (D z ∨ P z)) i j)
    (q : Path b (fun z => inside B z ∧ ¬ D z) i j) :
    Path b P i j := by
  let A := Path b P i
  let w := fun z => if A z then (1:ℤ) else 0
  have l : constantOn b P w := by
    intro x y a d e
    have m : A x ↔ A y := ⟨fun t => t.more e d,fun t => t.more (linkRev e) a⟩
    simp only [w,m]
  have t : labels B b D w := fun _ _ a d => l _ _ (r _ a) (r _ d)
  have z := onSide t q (fun _ a => a)
  have m : V B D w i - w i = V B D w j - w j := by
    apply valPath (f := fun z => V B D w z - w z) h
    intro x y a d e
    by_cases p : D x
    · have := through l r a.1 d.1 e p d.2; omega
    by_cases k : D y
    · have := through l r d.1 a.1 (linkRev e) k a.2; omega
    rw [level t a.1 d.1 p k e,l _ _ (a.2.resolve_left p) (d.2.resolve_left k) e]
  have eq : w i = w j := by omega
  have s : A i := .start u
  by_contra e
  have d : ¬ A j := e
  simp [w,s,d] at eq
#print axioms detour
end
end Ant.Site.Grid
