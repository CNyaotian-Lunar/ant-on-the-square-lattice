import Confined
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
def arm (p : ℝ) (k : ℕ) := {u : Marks | ∃ y ∈ cluster (openAt p u), k < y.1.natAbs}
theorem armMeas (p : ℝ) (k : ℕ) : MeasurableSet (arm p k) := by
  have e : arm p k = ⋃ ds : List Direction,
      {u : Marks | k < (trace origin ds).1.natAbs ∧ live (openAt p u) origin ds} := by
    ext u
    simp only [arm,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨y,⟨ds,rfl,hw⟩,hk⟩
      exact ⟨ds,hk,hw⟩
    · rintro ⟨ds,hk,hw⟩
      exact ⟨_,⟨ds,rfl,hw⟩,hk⟩
  rw [e]
  apply MeasurableSet.iUnion
  intro ds
  by_cases h : k < (trace origin ds).1.natAbs
  · simpa [h] using liveMeas p origin ds
  · simp [h]

def cost (p : ℝ) (k : ℕ) := (arm p k).indicator (fun _ => 2*(k:ℝ)+1)
theorem costBound (p : unitInterval) (u : Marks) (n : ℕ) :
    (worldSum (config p u) n origin : ℝ) ≤ 8^n * ∑ k ∈ range n, cost p k u := by
  classical
  apply endpointBound
  intro ds l
  let y := follow (config p u) origin ds
  have len : y.1.natAbs ≤ n := by
    have e := walkLimit (config p u) origin ds
    simp [origin] at e
    exact e.trans l
  have on (k : ℕ) (hk : k < y.1.natAbs) : u ∈ arm p k := by
    have ho : config p u origin = true := by
      by_contra h
      simp [y,stops _ h ds,origin] at hk
    have mem := (endpoints (config p u) y).mpr ⟨ho,ds,rfl⟩
    refine ⟨y,?_,hk⟩
    have eq : (fun x => config p u x = true) = openAt p u := by
      funext x
      simp [config,openAt]
    rw [eq] at mem
    exact mem
  have odd (j : ℕ) : ∑ k ∈ range j, (2*(k:ℝ)+1) = (j:ℝ)^2 := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring
  have s : ∑ k ∈ range y.1.natAbs, cost p k u = (y.1:ℝ)^2 := by
    rw [sum_congr (s₁ := range y.1.natAbs) (f := fun k => cost p k u) rfl (g := fun k : ℕ => 2*(k:ℝ)+1)
      (fun k hk => Set.indicator_of_mem (on k (mem_range.mp hk)) _),odd]
    simp [Int.cast_natAbs]
  rw [show follow (config p u) origin ds = y from rfl,← s]
  apply sum_le_sum_of_subset_of_nonneg (range_mono len)
  intro k _ _
  exact Set.indicator_nonneg (fun _ _ => by positivity) _
#print axioms costBound
end
end Ant.Site
