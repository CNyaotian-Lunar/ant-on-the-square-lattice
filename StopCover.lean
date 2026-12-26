import StopCell
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem stopCover {ι : Type} (p : unitInterval) (L : Finset ι)
    (s : ι → Finset Point) (E : ι → Env → Prop)
    {A P : Env → Prop} {t : Finset Point} (h : localEvent P t)
    (a : ∀ i ∈ L, localEvent (E i) (s i))
    (dis : ∀ i ∈ L, ∀ j ∈ L, ∀ ω, E i ω → E j ω → i = j)
    (cov : ∀ ω, A ω → ∃ i ∈ L, E i ω) {c : ℝ} (hc : 0 ≤ c)
    (k : ∀ i ∈ L, ∀ ω, E i ω → c ≤ prob p (fun η => P (splice (s i) ω η))) :
    prob p A * c ≤ prob p P := by
  let U := fun i => {u | E i (config p u)}
  let V := fun i => {u | E i (config p u) ∧ P (config p u)}
  have e : {u | A (config p u)} ⊆ ⋃ i ∈ L, U i := by
    intro u g
    obtain ⟨i,m,r⟩ := cov _ g
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨m,r⟩⟩
  have l : (⋃ i ∈ L, V i) ⊆ {u | P (config p u)} := by
    intro u r
    obtain ⟨i,b⟩ := Set.mem_iUnion.mp r
    obtain ⟨_,q⟩ := Set.mem_iUnion.mp b
    exact q.2
  have m (i) (hi : i ∈ L) : MeasurableSet (V i) :=
    (finiteEvent p _ _ (a i hi)).inter (finiteEvent p _ _ h)
  have d : (L : Set ι).PairwiseDisjoint V := by
    intro i hi j hj ne
    exact Set.disjoint_left.mpr (fun u v w => ne (dis i hi j hj _ v.1 w.1))
  apply (mul_le_mul_of_nonneg_right ((measureReal_mono e (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)) hc).trans
  rw [sum_mul]
  apply (sum_le_sum (s := L) (fun i hi => stopCell p (a i hi) h (k i hi))).trans
  apply le_trans _ (measureReal_mono l (measure_ne_top _ _))
  rw [measureReal_biUnion_finset d m]
  exact le_rfl
#print axioms stopCover
end
end Ant.Site
