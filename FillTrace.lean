import Aspect
namespace Ant.Site
noncomputable section
def filled (P : Point → Prop) (i : Point) :=
  P i ∨ ∃ u v : Point, P u ∧ P v ∧ near u v 1 ∧ i = (u.1,v.2)
theorem fillTrace {P : Point → Prop} {x y : Point}
    (t : traceOn P (fun i j => near i j 1) x y) : traceOn (filled P) adj x y := by
  induction t with
  | start a => exact .start (.inl a)
  | @more u v t l e ih =>
    by_cases eq : u = v
    · exact eq ▸ ih
    by_cases a : adj u v
    · exact ih.more a (.inl e)
    have h : filled P (u.1,v.2) := .inr ⟨u,v,t.last,e,l,rfl⟩
    simp only [Prod.ext_iff,adj,near] at eq l a
    have r : adj u (u.1,v.2) := by unfold adj; dsimp; omega
    have s : adj (u.1,v.2) v := by unfold adj; dsimp; omega
    exact (ih.more r h).more s (.inl e)
theorem meetTrace {P Q : Point → Prop} {x y d e : Point} {b : Bool}
    (h : traceOn P (link b) x y) (g : traceOn Q (link b) d e)
    (a : ∀ u, P u → d.1 ≤ u.1 ∧ u.1 ≤ e.1)
    (t : ∀ v, Q v → x.2 ≤ v.2 ∧ v.2 ≤ y.2) :
    ∃ i j, P i ∧ Q j ∧ (i = j ∨ link b i j) := by
  by_contra z
  have k : traceOn Q (fun i j => near i j 1) d e := by
    clear z a t
    induction g with
    | start u => exact .start u
    | more _ l w ih => exact ih.more (linkNear l) w
  cases b
  · apply fluxExclude (fillTrace h) k _ _ t
    · rintro i j p q rfl
      rcases p with u|⟨u,v,l,_,m,rfl⟩
      · exact z ⟨_,_,u,q,.inl rfl⟩
      · exact z ⟨_,_,l,q,.inr (by change near u (u.1,v.2) 1; unfold near at *; dsimp; omega)⟩
    · rintro i (u|⟨u,v,l,_,_,rfl⟩)
      · exact a i u
      · exact a u l
  · exact fluxExclude h k (fun i j p q r => z ⟨i,j,p,q,.inl r⟩) a t
#print axioms meetTrace
end
end Ant.Site
