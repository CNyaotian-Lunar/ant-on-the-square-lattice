import RaySum
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem raySurvive (p : unitInterval) {n : ℕ} (hn : 0 < n) :
    {u | litSet (foot (4*n)) (config p u)} ⊆
      survives p.val ∪ ⋃ j : ℕ, rayBad p (foot (4*n)) (20^j*n) := by
  intro u hu
  by_cases a : clearRay (config p u)
  · left
    have e : (fun i => config p u i = true) = openAt p.val u := by
      funext i; simp [config,openAt]
    change (cluster (openAt p.val u)).Infinite
    rw [← e]
    exact rayInfinite a
  right
  unfold clearRay at a
  push_neg at a
  obtain ⟨i,y,t,r⟩ := a
  have w : 4*n ≤ i := by
    by_contra! k
    have z := (show litSet (foot (4*n)) (config p u) from hu) (i,0)
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr k,rfl⟩)
    have v := t.rev.last
    rw [z] at v
    contradiction
  obtain ⟨j,l,h⟩ := rayScale hn w
  obtain ⟨x,m,v⟩ := rayNetCover (by positivity) h
  exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr
    ⟨m,hu,((i:ℤ),0),v,y,t,l.trans r⟩⟩⟩
theorem darkSeed {p : unitInterval} (a : 0 < p.val) {n : ℕ} (hn : 0 < n)
    (h : prob p (band false origin n) ≤ seedVal) : 0 < theta p.val := by
  let s := foot (4*n)
  have u := (measureReal_mono (μ := law) (raySurvive p hn) (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  change prob p (litSet s) ≤ theta p.val + law.real (⋃ j : ℕ, rayBad p s (20^j*n)) at u
  have z : 0 < prob p (litSet s) := by rw [litProb]; positivity
  linarith [raySum hn h s]
#print axioms darkSeed
end
end Ant.Site
