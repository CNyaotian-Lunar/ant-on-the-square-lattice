import MatchSplit
import DyadicMiss
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def darkEvent (p : unitInterval) (n : ℕ) (x : Point) :=
  {u : Marks | reaches (config p u) x n}
def darkProb (p : unitInterval) (n : ℕ) :=
  ⨆ x : Point, law.real (darkEvent p n x)
theorem darkMeas (p : unitInterval) (n : ℕ) (x : Point) : MeasurableSet (darkEvent p n x) :=
  finiteEvent p _ _ (reachLocal x n)
theorem darkLe (p : unitInterval) (n : ℕ) (x : Point) :
    law.real (darkEvent p n x) ≤ darkProb p n :=
  le_ciSup (show BddAbove (Set.range (fun z => law.real (darkEvent p n z))) from
    ⟨1,by rintro _ ⟨z,rfl⟩; exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq measureReal_univ_eq_one⟩) x
theorem darkPos (p : unitInterval) (n : ℕ) : 0 ≤ darkProb p n :=
  measureReal_nonneg.trans (darkLe p n origin)
theorem unionDark (p : unitInterval) (n : ℕ) (s : Finset Point) :
    law.real (⋃ z ∈ s, darkEvent p n z) ≤ s.card * darkProb p n := by
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa using sum_le_sum (s := s) (fun i _ => darkLe p n i)
theorem darkDouble (p : unitInterval) : Doubles (darkProb p) := by
  intro n hn
  apply ciSup_le
  intro x
  let U := ⋃ z ∈ block x n, darkEvent p n z
  have m : MeasurableSet U := Finset.measurableSet_biUnion _ (fun z _ => darkMeas _ _ _)
  apply (spliceBound p (block x (n-1)) _ _ (reachLocal x (2*n))
    _ U (darkMeas p n x) m ?_).trans
  · apply (mul_le_mul (darkLe p n x) (unionDark p n (block x n))
      measureReal_nonneg (darkPos p n)).trans
    rw [blockSize]
    push_cast
    have v : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have w : (2*(n:ℝ)+1)^2 ≤ 9*(n:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right w (sq_nonneg (darkProb p n))]
  · intro u v h
    obtain ⟨a,z,hz,b⟩ := splitDark _ _ _ _ hn h
    exact ⟨a,Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,b⟩⟩⟩
#print axioms darkDouble
end
end Ant.Site
