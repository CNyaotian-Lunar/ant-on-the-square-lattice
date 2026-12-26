import GridTrace
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
theorem along (b : Bool) (g : ℤ → Point) (x y : ℤ) (h : x ≤ y)
    (a : ∀ z, x ≤ z → z ≤ y → P (g z))
    (d : ∀ z, adj (g z) (g (z+1))) : Path b P (g x) (g y) := by
  induction y, h using Int.le_induction with
  | base => exact .start (a _ le_rfl le_rfl)
  | succ y h ih =>
    exact (ih (fun z l r => a z l (by omega))).more (sideLink _ (d y)) (a _ (by omega) le_rfl)
def pool (B : Box) (b : Bool) (P : Point → Prop) :=
  Path (!b) (fun z => inside B z ∧ P z) (B.l,B.d)
def bank (B : Box) (b : Bool) (P : Point → Prop) := rim B b (pool B b P)
theorem wet (a : inside B i) (d : i.2 = B.d)
    (f : ∀ x, inside B x → x.2 = B.d → P x) : pool B b P i := by
  obtain ⟨x,y⟩ := i
  change y = B.d at d
  subst y
  apply along (!b) (fun z => (z,B.d)) B.l x a.1
  · intro z u v
    have m : inside B (z,B.d) := by simp only [inside] at *; omega
    exact ⟨m,f _ m rfl⟩
  · intro z; simp [adj]
theorem wetPath (h : pool B b P i) :
    Path (!b) (fun z => inside B z ∧ pool B b P z) (B.l,B.d) i := by
  unfold pool at *
  induction h with
  | start a => exact .start ⟨a.1,.start a⟩
  | more t u v ih => exact ih.more u ⟨v.1,t.more u v⟩
theorem bankOut (h : bank B b P i) : ¬ P i := by
  obtain ⟨z,_,p,l⟩ := h.2.2
  exact fun a => h.2.1 (p.more l ⟨h.1,a⟩)
theorem slide (b : Bool) (u : inside B i) (t : ¬ pool B b P i)
    (f : ∀ x, inside B x → x.2 = B.d → P x) :
    ∃ j, j.1 = i.1 ∧ j.2 ≤ i.2 ∧ bank B b P j ∧
      Path b (fun z => inside B z ∧ ¬ pool B b P z) j i := by
  obtain ⟨x,y⟩ := i
  have h : B.d ≤ y := u.2.2.1
  induction y,h using Int.le_induction with
  | base => exact (t (wet u rfl f)).elim
  | succ y a ih =>
    have m : inside B (x,y) := by simp only [inside] at *; omega
    have e : adj (x,y) (x,y+1) := by simp [adj]
    by_cases k : pool B b P (x,y)
    · exact ⟨_,rfl,le_rfl,⟨u,t,_,m,k,sideLink _ e⟩,.start ⟨u,t⟩⟩
    obtain ⟨j,r,l,w,p⟩ := ih m k
    exact ⟨j,r,by simp only at l ⊢; omega,w,p.more (sideLink _ e) ⟨u,t⟩⟩
theorem bankJoin (h : Path b (fun z => inside B z ∧ ¬ pool B b P z) i j)
    (u : bank B b P i) (v : bank B b P j) : Path b (bank B b P) i j :=
  rimJoin h u v fun _ _ _ _ a d => traceJoin (reverse (wetPath a)) (wetPath d)
#print axioms bankJoin
end
end Ant.Site.Grid
