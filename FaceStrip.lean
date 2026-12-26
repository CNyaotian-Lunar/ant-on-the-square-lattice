import FaceBox
namespace Ant.Site
open Finset
noncomputable section
def strip (x : Point) (n : ℕ) (f : Face) :=
  (block x (3*n)).filter (fun y => (n:ℤ) < side x y f)
def shortCross (x : Point) (n : ℕ) (f : Face) (b : Bool) (ω : Env) :=
  ∃ u v, side x u f = (n:ℤ)+1 ∧ side x v f = (3:ℤ)*n ∧
    trail b (mask (strip x n f) b ω) u v
theorem tailStrip {x y : Point} {n : ℕ} {b : Bool} {ω : Env} (f : Face)
    (h : trail b (mask (block x (3*n)) b (splice (block x n) (fun _ => b) ω)) x y)
    (e : (n:ℤ) < side x y f) :
    ∃ u, side x u f = (n:ℤ)+1 ∧ trail b (mask (strip x n f) b ω) u y := by
  induction h with
  | start => cases f <;> simp [side] at e <;> omega
  | @more u v _ l a ih =>
    have j : v ∉ block x n := by
      rw [inBlock]
      unfold near
      cases f <;> simp only [side] at e <;> omega
    have z : mask (strip x n f) b ω v = b := by
      simpa [mask,strip,e,splice,j] using a
    by_cases i : (n:ℤ) < side x u f
    · obtain ⟨w,r,t⟩ := ih i
      exact ⟨w,r,t.more l z⟩
    have m := sideStep x l f
    exact ⟨v,by omega,.start z⟩
theorem wiredCross {x : Point} {n : ℕ} {b : Bool} {ω : Env} (hn : 0 < n)
    (w : wired b x n ω) : ∃ f, shortCross x n f b ω := by
  obtain ⟨y,h,r⟩ := w
  obtain ⟨v,t,l⟩ := (firstFace (r := 3*n) h).resolve_left (fun z => (not_lt.mpr r) z.1)
  obtain ⟨f,e⟩ := faceAt t
  push_cast at e
  obtain ⟨u,a,d⟩ := tailStrip f l (by omega)
  exact ⟨f,u,v,a,e,d⟩
#print axioms wiredCross
end
end Ant.Site
