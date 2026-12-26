import Relabel
namespace Ant.Site
open Finset
noncomputable section
def band (b : Bool) (x : Point) (n : ℕ) (ω : Env) :=
  ∃ y ∈ block x n, spans b y (4*n) ω
theorem bandLocal (b : Bool) (x : Point) {n : ℕ} (h : 0 < n) :
    localEvent (band b x n) (block x (5*n)) := by
  rintro ω η e ⟨y,m,t⟩
  refine ⟨y,m,spanLocal b y (4*n) (by omega) ω η ?_ t⟩
  intro z j
  apply e
  rw [inBlock] at m j ⊢
  unfold near at *
  omega
def slide (v x : Point) : Point := (x.1+v.1,x.2+v.2)
theorem slideRad (v x y : Point) : radius (slide v x) (slide v y) = radius x y := by
  simp [radius,slide]
theorem trailSlide {b : Bool} {x y : Point} {ω η : Env} (v : Point)
    (a : ∀ i, ω i = η (slide v i)) (h : trail b ω x y) :
    trail b η (slide v x) (slide v y) := by
  induction h with
  | start e => exact .start ((a _).symm.trans e)
  | more _ l e ih =>
    exact ih.more (by simpa [link,near,adj,slide] using l) ((a _).symm.trans e)
theorem bandSlide {b : Bool} {x : Point} {n : ℕ} {ω η : Env} (v : Point)
    (a : ∀ i, ω i = η (slide v i)) (h : band b x n ω) : band b (slide v x) n η := by
  obtain ⟨y,m,z,t,e⟩ := h
  refine ⟨slide v y,?_,slide v z,trailSlide v a t,by rwa [slideRad]⟩
  simpa [inBlock,near,slide] using m
theorem bandProb (p : unitInterval) (b : Bool) (x : Point) {n : ℕ} (h : 0 < n) :
    prob p (band b origin n) = prob p (band b x n) := by
  apply sameProb p (T := slide x) _ (bandLocal b origin h) (bandLocal b x h)
  · intro ω
    constructor
    · intro a
      simpa [slide,origin] using bandSlide x (η := ω) (fun _ => rfl) a
    · intro a
      simpa [slide,origin] using bandSlide (-x.1,-x.2) (η := ω ∘ slide x)
        (by intro i; simp [slide]) a
  · intro u v a
    simpa [slide,Prod.ext_iff] using a
#print axioms bandProb
end
end Ant.Site
