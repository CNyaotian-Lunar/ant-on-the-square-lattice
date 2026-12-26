import Threshold
namespace Ant.Site
open Direction
noncomputable section
theorem stops (ω : Env) (h : ω origin ≠ true) (ds : List Direction) :
    follow ω origin ds = origin := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simpa [follow,nextSite,h] using ih

theorem walkLimit (ω : Env) (x : Point) (ds : List Direction) :
    (follow ω x ds).1.natAbs ≤ x.1.natAbs + ds.length := by
  induction ds generalizing x with
  | nil => simp [follow]
  | cons d ds ih =>
    have le : (nextSite ω x d).1.natAbs ≤ x.1.natAbs + 1 := by
      rw [nextSite]
      split
      · cases d <;> simp [offset,step] <;> omega
      · omega
    rw [follow,List.length_cons]
    exact (ih _).trans (by omega)

theorem endpointBound (ω : Env) (n : ℕ) (x : Point) (C : ℝ)
    (h : ∀ ds : List Direction, ds.length ≤ n → ((follow ω x ds).1:ℝ)^2 ≤ C) :
    (worldSum ω n x : ℝ) ≤ 8^n*C := by
  induction n generalizing x with
  | zero =>
    have e := h [] (by simp)
    simpa [worldSum,follow,pow_two] using e
  | succ n ih =>
    have u := ih x (fun ds l => h ds (Nat.le_succ_of_le l))
    have v (d : Direction) := ih (nextSite ω x d) (fun ds l =>
      h (d::ds) (Nat.succ_le_succ l))
    rw [worldSum,pow_succ]
    push_cast
    linarith [v east,v west,v north,v south]
#print axioms endpointBound
end
end Ant.Site
