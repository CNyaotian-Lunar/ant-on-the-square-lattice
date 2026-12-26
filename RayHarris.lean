import RayInfinite
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
def litSet (s : Finset Point) (ω : Env) := ∀ i ∈ s, ω i = true
theorem litLikely (p : unitInterval) (s : Finset Point) :
    Likely p true (litSet s) (prob p (litSet s)) := by
  refine ⟨⟨s,?_⟩,?_,measureReal_nonneg,le_rfl⟩
  · intro ω η e h i hi
    exact (e i hi).symm.trans (h i hi)
  · intro i ω h j hj
    by_cases a : j = i
    · simp [put,a]
    · simpa [put,a] using h j hj
theorem litProb (p : unitInterval) (s : Finset Point) :
    prob p (litSet s) = p.val^s.card := by
  rw [← probOn]
  have z : {u | litSet s (config p u)} = allOn p s := by
    ext u
    simp [litSet,config,allOn,Set.pi]
  exact congrArg law.real z
theorem noBandLikely (p : unitInterval) (x : Point) {n : ℕ} (hn : 0 < n) :
    Likely p true (fun ω => ¬ band false x n ω) (1-prob p (band false x n)) := by
  refine ⟨⟨_,negLocal (bandLocal false x hn)⟩,?_,sub_nonneg.mpr (probLe _ _),
    (negGain p (bandLocal false x hn)).1.symm.le⟩
  intro i ω h r
  obtain ⟨y,m,t⟩ := r
  apply h
  refine ⟨y,m,spanMono ?_ t⟩
  intro j
  by_cases e : j = i <;> simp [put,e]
#print axioms noBandLikely
def hitBad (p : unitInterval) (s : Finset Point) (n : ℕ) (x : Point) :=
  {u | litSet s (config p u) ∧ band false x n (config p u)}
theorem badBound (p : unitInterval) (s : Finset Point) {n : ℕ} (hn : 0 < n) (x : Point) :
    law.real (hitBad p s n x) ≤ prob p (litSet s)*prob p (band false origin n) := by
  have w := ((litLikely p s).both (noBandLikely p x hn)).bound
  let U := {u | litSet s (config p u)}
  let V := {u | band false x n (config p u)}
  have a : MeasurableSet U := by
    obtain ⟨t,l⟩ := (litLikely p s).loc
    exact finiteEvent _ _ _ l
  have e : MeasurableSet V := finiteEvent _ _ _ (bandLocal false x hn)
  have k := measureReal_diff (μ := law) (Set.inter_subset_left (s := U) (t := V)) (a.inter e)
  have j : U \ (U ∩ V) = {u | litSet s (config p u) ∧ ¬band false x n (config p u)} := by
    ext u; exact ⟨fun h => ⟨h.1,fun g => h.2 ⟨h.1,g⟩⟩,fun h => ⟨h.1,fun g => h.2 g.2⟩⟩
  rw [j] at k
  rw [bandProb p false x hn]
  change law.real (U ∩ V) ≤ law.real U * law.real V
  unfold prob at w
  unfold U V at *
  linarith
#print axioms badBound
end
end Ant.Site
