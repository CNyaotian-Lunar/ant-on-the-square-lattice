import EscapeBox
namespace Ant.Site
open Direction
theorem ray (U : Point → Prop) (h : ∀ x, U x) (n : ℕ) :
    ((n : ℤ),0) ∈ cluster U := by
  change paths U origin _
  apply (equiv _ _ _).mpr
  refine ⟨h _,?_⟩
  induction n with
  | zero => exact .refl
  | succ n ih =>
    refine ih.tail ⟨?_,h _⟩
    apply (directions _ _).mpr
    exact ⟨east,by simp [offset,step]⟩

theorem allOpenInfinite (U : Point → Prop) (h : ∀ x, U x) : (cluster U).Infinite := by
  have inj : Function.Injective (fun n : ℕ => ((n : ℤ), (0 : ℤ))) := by
    intro i j e
    simp at e
    exact e
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  exact ray U h n

theorem closedEmpty (U : Point → Prop) (h : ¬U origin) : cluster U = ∅ := by
  ext y
  constructor
  · intro e;exact (h ((equiv _ _ _).mp e).1).elim
  · simp

#print axioms allOpenInfinite
end Ant.Site
