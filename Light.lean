import ClosedSlope
namespace Ant.Site
open MeasureTheory
noncomputable section
def light (ω : Env) (x y : Point) := paths (fun z => ω z = true) x y
def bright (x : Point) (n : ℕ) (ω : Env) :=
  ∃ y, light ω x y ∧ ¬near x y n
theorem brightLocal (x : Point) (n : ℕ) : localEvent (bright x n) (block x (n+1)) := by
  rintro ω η e ⟨y,h,t⟩
  suffices r : light η x y ∨ bright x n η from r.elim (fun v => ⟨y,v,t⟩) id
  obtain ⟨a,k⟩ := (equiv _ _ _).mp h
  clear t h
  induction k with
  | refl =>
    left
    exact (equiv _ _ _).mpr ⟨(e x ((inBlock _ _ _).mpr (by simp [near]))).symm.trans a,.refl⟩
  | @tail u v _ l ih =>
    rcases ih with b|b
    · by_cases m : near x u n
      · have c : v ∈ block x (n+1) := by
          rw [inBlock]
          have d := l.1
          unfold near at *
          unfold adj at d
          omega
        obtain ⟨a',r⟩ := (equiv _ _ _).mp b
        exact Or.inl ((equiv _ _ _).mpr ⟨a',r.tail ⟨l.1,(e v c).symm.trans l.2⟩⟩)
      · exact Or.inr ⟨u,b,m⟩
    · exact Or.inr b

theorem openDominated (p : unitInterval) (n : ℕ) :
    law.real (arm p n) ≤ prob p (bright origin n) := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro u ⟨y,a,h⟩
  have z : (fun x => config p u x = true) = openAt p u := by
    funext x; simp [config,openAt]
  refine ⟨y,?_,?_⟩
  · unfold light; rw [z]; exact a
  · simp only [near,origin];omega
#print axioms brightLocal
#print axioms openDominated
end
end Ant.Site
