import RobustMean
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
theorem finiteEvent (p : unitInterval) (s : Finset Point) (P : Env → Prop)
    (loc : ∀ ω η, (∀ x ∈ s, ω x = η x) → P ω → P η) :
    MeasurableSet {u | P (config p u)} := by
  let F := fun t : Finset Point => fun x => decide (x ∈ t)
  have eq : {u | P (config p u)} = ⋃ t : Finset Point,
      {u | P (F t) ∧ ∀ x ∈ s, config p u x = F t x} := by
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · intro h
      let t := s.filter (fun x => config p u x = true)
      have e (x) (hx : x ∈ s) : config p u x = F t x := by simp [F,t,hx]
      exact ⟨t,loc _ _ e h,e⟩
    · rintro ⟨t,h,e⟩
      exact loc _ _ (fun x hx => (e x hx).symm) h
  rw [eq]
  apply MeasurableSet.iUnion
  intro t
  by_cases h : P (F t)
  · simp only [h,true_and,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro x
    apply MeasurableSet.iInter
    intro _
    have m : MeasurableSet {u : Marks | u x ≤ p} := measurableSet_le
      (measurable_pi_apply x) measurable_const
    cases e : F t x with
    | true => simpa [config] using m
    | false => simpa [config,Set.compl_setOf] using m.compl
  · simp [h]

theorem strongMeas (p : unitInterval) (N : ℕ) (δ : ℝ) : MeasurableSet (strongBox p N δ) := by
  apply finiteEvent p (square N) (fun ω => robust N ω δ)
  intro ω η e h D sub l S left right
  obtain ⟨x,hx,y,hy,a,b,c,d,u,v,k⟩ := h D sub l S left right
  exact ⟨x,hx,y,hy,a,b,c,d,(e x hx).symm.trans u,(e y hy).symm.trans v,k⟩
#print axioms strongMeas
end
end Ant.Site
