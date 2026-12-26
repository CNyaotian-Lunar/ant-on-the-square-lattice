import InnerLink
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def axisBox (w h : ℕ) := Icc (0:ℤ) w ×ˢ Icc (0:ℤ) h
def axisCross (b : Bool) (w h : ℕ) (ω : Env) :=
  ∃ u v : Point, u.1 = 0 ∧ v.1 = w ∧ trail b (mask (axisBox w h) b ω) u v
theorem axisLocal (b : Bool) (w h : ℕ) : localEvent (axisCross b w h) (axisBox w h) := by
  intro ω η a
  have e : mask (axisBox w h) b ω = mask (axisBox w h) b η := by
    funext i
    by_cases t : i ∈ axisBox w h
    · simp [mask,t,a i t]
    · simp [mask,t]
  unfold axisCross; rw [e]; exact id
theorem pullLocal {s : Finset Point} {P : Env → Prop} (h : localEvent P s) (T : Point → Point) :
    localEvent (fun ω => P (ω ∘ T)) (s.image T) := by
  intro ω η e
  exact h _ _ (fun i hi => e _ (mem_image_of_mem T hi))
theorem mapBound {p : unitInterval} {s : Finset Point} {P Q : Env → Prop} (h : localEvent P s)
    {T : Point → Point} (j : Function.Injective T) (a : ∀ ω, P (ω ∘ T) → Q ω) :
    prob p P ≤ prob p Q := by
  rw [sameProb p j h (pullLocal h T) (fun _ => Iff.rfl)]
  exact measureReal_mono (fun _ t => a _ t) (measure_ne_top _ _)
theorem trailMap {b : Bool} {ω : Env} {s t : Finset Point} {x y : Point} {T : Point → Point}
    (l : ∀ i j, link b i j → link b (T i) (T j)) (m : ∀ i ∈ s, T i ∈ t)
    (a : trail b (mask s b (ω ∘ T)) x y) :
    trail b (mask t b ω) (T x) (T y) := by
  have e (i) (u : mask s b (ω ∘ T) i = b) : mask t b ω (T i) = b := by
    by_cases v : i ∈ s
    · simpa [mask,v,m i v] using u
    · cases b <;> simp [mask,v] at u
  induction a with
  | start u => exact .start (e _ u)
  | more _ k u ih => exact ih.more (l _ _ k) (e _ u)
#print axioms mapBound
end
end Ant.Site
