import MatchPath
namespace Ant.Site
noncomputable section
def reaches (ω : Env) (x : Point) (n : ℕ) := n ≤ 1 ∨ longDark ω x (n-1)
theorem reachLocal (x : Point) (n : ℕ) :
    localEvent (fun ω => reaches ω x n) (block x (n-1)) := by
  intro ω η e r
  by_cases l : n ≤ 1
  · exact Or.inl l
  exact Or.inr (localDark x (n-1) (by omega) _ _ e (r.resolve_left l))

theorem lastExit (ω η : Env) (x : Point) (n : ℕ) (hn : 0 < n)
    (y : Point) (h : dark (splice (block x (n-1)) ω η) x y) :
    near x y (n-1) ∨ ∃ z ∈ block x n, dark η z y := by
  induction h with
  | start => left; simp [near]
  | @more u v _ b c ih =>
    by_cases d : near x v (n-1)
    · exact Or.inl d
    right
    have l : η v = false := by simpa [splice,inBlock,d] using c
    rcases ih with t | ⟨z,hz,r⟩
    · refine ⟨v,(inBlock _ _ _).mpr ?_,.start l⟩
      unfold near at *
      omega
    · exact ⟨z,hz,.more r b l⟩

theorem splitDark (ω η : Env) (x : Point) (n : ℕ) (hn : 0 < n)
    (h : reaches (splice (block x (n-1)) ω η) x (2*n)) :
    reaches ω x n ∧ ∃ z ∈ block x n, reaches η z n := by
  obtain ⟨y,r,t⟩ := h.resolve_left (by omega)
  have far : ¬near x y (n-1) := by unfold near at *; omega
  obtain ⟨z,hz,k⟩ := (lastExit ω η x n hn y r).resolve_left far
  refine ⟨reachLocal x n _ ω (fun i hi => by simp [splice,hi]) (Or.inr ⟨y,r,?_⟩),
    z,hz,?_⟩
  · unfold near at *; omega
  · by_cases l : n ≤ 1
    · exact Or.inl l
    apply Or.inr
    refine ⟨y,k,?_⟩
    rw [inBlock] at hz
    unfold near at *
    omega
#print axioms splitDark
end
end Ant.Site
