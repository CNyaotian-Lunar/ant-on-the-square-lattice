import ShoreView
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
def foldAt (n : ℕ) (i : Point) : Point := (min i.1 (32*n-i.1),i.2)
def dry (n : ℕ) (b : Bool) (ω : Env) (i : Point) :=
  inside (small n) i ∧ ¬ basin n b ω i
def fresh (n : ℕ) (b : Bool) (ω η : Env) (i : Point) :=
  within (wide n) b η i ∧ ¬ basin n b ω (foldAt n i)
theorem foldLeft (a : i.1 ≤ 16*(n:ℤ)) : foldAt n i = i := by
  simp [foldAt,min_eq_left (show i.1 ≤ 32*(n:ℤ)-i.1 by omega)]
theorem foldRight (a : 16*(n:ℤ) ≤ i.1) : foldAt n i = reflectX n i := by
  simp [foldAt,reflectX,min_eq_right (show 32*(n:ℤ)-i.1 ≤ i.1 by omega)]
theorem foldMem (h : i ∈ wide n) : inside (small n) (foldAt n i) := by
  have t := spanMem.mp h
  simp only [inside,spanBox,small,foldAt] at *; omega
theorem foldStep (n : ℕ) (a : link b i j) : link b (foldAt n i) (foldAt n j) := by
  have t := linkNear a
  have r : (i.1 ≤ 16*(n:ℤ) ∧ j.1 ≤ 16*(n:ℤ)) ∨ (16*(n:ℤ) ≤ i.1 ∧ 16*(n:ℤ) ≤ j.1) :=
    by unfold near at t; omega
  rcases r with ⟨u,v⟩|⟨u,v⟩
  · rwa [foldLeft u,foldLeft v]
  · rw [foldRight u,foldRight v]; exact refLink n _ _ a
theorem foldFresh (h : Path b (fresh n b ω η) i j) :
    Path b (dry n b ω) (foldAt n i) (foldAt n j) := by
  induction h with
  | start u => exact .start ⟨foldMem u.1.1,u.2⟩
  | more _ l e ih => exact ih.more (foldStep _ l) ⟨foldMem e.1.1,e.2⟩
theorem refFresh (h : Path b (fresh n b ω η) i j) :
    Path b (fresh n b ω (η ∘ reflectX n)) (reflectX n i) (reflectX n j) := by
  have r (z : Point) (a : fresh n b ω η z) : fresh n b ω (η ∘ reflectX n) (reflectX n z) := by
    have t : foldAt n (reflectX n z) = foldAt n z := by simp [foldAt,reflectX,min_comm]
    exact ⟨⟨refWide n _ a.1.1,by simpa [refTwice] using a.1.2⟩,by rw [t]; exact a.2⟩
  induction h with
  | start u => exact .start (r _ u)
  | more _ l e ih => exact ih.more (refLink _ _ _ l) (r _ e)
theorem freshEither (h : fresh n b ω η i) :
    lag n b ω i ∨ within (wide n) b (sewn n b ω η) i := by
  by_cases m : i ∈ sight n b ω
  · rcases (mem_filter.mp m).2 with a|a
    · have r := a.last.1.2.1
      exact .inl ⟨a,by simpa only [foldLeft (n := n) (i := i) r] using h.2⟩
    · exact .inr ⟨h.1.1,shoreSewn a η⟩
  · exact .inr ⟨h.1.1,by simpa [sewn,splice,m] using h.1.2⟩
#print axioms freshEither
end
end Ant.Site.Grid
