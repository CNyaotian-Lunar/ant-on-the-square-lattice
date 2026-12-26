import VertexEnergy
namespace Ant.Site
open Direction Finset
noncomputable section
def width (m : ℤ) (f : Field) (ω : Env) : ℤ :=
  max 0 (max (max (jump m f ω east) (jump m f ω west))
    (max (jump m f ω north) (jump m f ω south)))
theorem widthPos (m : ℤ) (f : Field) (ω : Env) : 0 ≤ width m f ω := le_max_left _ _
theorem widthLe (m : ℤ) (f : Field) (ω : Env) (d : Direction) :
    jump m f ω d ≤ width m f ω := by
  unfold width
  cases d <;> omega

theorem widthSq (m : ℤ) (f : Field) (ω : Env) : width m f ω ^ 2 ≤ localE m f ω := by
  have a := sq_nonneg (jump m f ω east)
  have b := sq_nonneg (jump m f ω west)
  have c := sq_nonneg (jump m f ω north)
  have d := sq_nonneg (jump m f ω south)
  have h (x y : ℤ) {z : ℤ} (hx : x^2 ≤ z) (hy : y^2 ≤ z) : (max x y)^2 ≤ z := by
    rcases le_total x y with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  unfold width localE
  refine h _ _ ?_ ?_
  · linarith
  apply h <;> apply h <;> linarith

def potential (m : ℤ) (f : Field) (ω : Env) (x : Point) :=
  m*x.1 + f (relative ω x)
theorem rise (m : ℤ) (f : Field) (ω : Env) (x y : Point) (hx : ω x = true)
    (hy : ω y = true) (h : adj x y) :
    potential m f ω y ≤ potential m f ω x + width m f (relative ω x) := by
  obtain ⟨d,rfl⟩ := (directions _ _).mp h
  have e : nextSite ω x d = offset x d := by simp [nextSite,hx,hy]
  have z := widthLe m f (relative ω x) d
  rw [jump,localStep,e] at z
  have c := coord ω x d
  rw [e] at c
  unfold potential
  rw [c]
  linarith

#print axioms rise
end
end Ant.Site
