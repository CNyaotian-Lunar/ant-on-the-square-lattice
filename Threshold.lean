import Law
import FullPlane
import Cut

namespace Ant.Site
open MeasureTheory
noncomputable section

def openAt (p : ℝ) (u : Marks) (x : Point) := (u x : ℝ) ≤ p
def survives (p : ℝ) := {u : Marks | (cluster (openAt p u)).Infinite}
def theta (p : ℝ) := law.real (survives p)
def pc := positivityCut theta

theorem oneTheta : theta 1 = 1 := by
  have e : survives 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    exact allOpenInfinite _ (fun x => (u x).property.2)
  rw [theta,e,measureReal_univ_eq_one]

theorem monoTheta : Monotone theta := by
  intro p q hp
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro u h
  exact Set.Infinite.mono (clusterMono (U := openAt p u) (V := openAt q u)
    (fun i t => le_trans t hp)) h

theorem pcSpec : 0 ≤ pc ∧ pc ≤ 1 ∧
    (∀ p : ℝ, 0 ≤ p → p < pc → theta p = 0) ∧
    (∀ p : ℝ, pc < p → p ≤ 1 → 0 < theta p) := by
  obtain ⟨l,r,a,b⟩ := cutSpec theta (by rw [oneTheta]; exact zero_lt_one)
    (fun _ _ _ h _ => monoTheta h)
  exact ⟨l,r,fun p hp lt => le_antisymm (le_of_not_gt (a p hp lt)) measureReal_nonneg,b⟩

def code : Direction → ℕ
  | .east => 0
  | .west => 1
  | .north => 2
  | .south => 3

instance : Countable Direction :=
  Function.Injective.countable (f := code) (by intro x y; cases x <;> cases y <;> simp [code])

theorem liveMeas (p : ℝ) (x : Point) (ds : List Direction) :
    MeasurableSet {u : Marks | live (openAt p u) x ds} := by
  have m (y : Point) : MeasurableSet {u : Marks | openAt p u y} :=
    measurableSet_le (measurable_subtype_coe.comp (measurable_pi_apply y)) measurable_const
  induction ds generalizing x with
  | nil => exact m x
  | cons d ds ih => exact (m x).inter (ih (offset x d))

theorem measurableSurvives (p : ℝ) : MeasurableSet (survives p) := by
  have decomp : survives p = ⋂ s : Finset Point, ⋃ ds : List Direction,
      {u : Marks | trace origin ds ∉ s ∧ live (openAt p u) origin ds} := by
    ext u
    simp only [survives, Set.mem_setOf_eq,escapeFin,Set.mem_iInter,Set.mem_iUnion]
    constructor
    · intro h s
      obtain ⟨_,ho,ds,rfl,hw⟩ := h s
      exact ⟨ds,ho,hw⟩
    · intro h s
      obtain ⟨ds,ho,hw⟩ := h s
      exact ⟨_,ho,ds,rfl,hw⟩
  rw [decomp]
  apply MeasurableSet.iInter
  intro s
  apply MeasurableSet.iUnion
  intro ds
  by_cases e : trace origin ds ∈ s
  · simp [e]
  · simpa [e] using liveMeas p origin ds
#print axioms pcSpec
#print axioms measurableSurvives
end
end Ant.Site
