import SingleHook
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem spliceEvent {P : Env → Prop} {t : Finset Point} (h : localEvent P t)
    (s : Finset Point) (ω : Env) : localEvent (fun η => P (splice s ω η)) t := by
  intro η ν e
  exact h _ _ (fun i hi => by simp [splice,e i hi])
theorem stopCell (p : unitInterval) {s t : Finset Point} {E P : Env → Prop}
    (a : localEvent E s) (h : localEvent P t) {c : ℝ}
    (k : ∀ ω, E ω → c ≤ prob p (fun η => P (splice s ω η))) :
    prob p E * c ≤ prob p (fun ω => E ω ∧ P ω) := by
  let B := fun ω => E ω ∧ P ω
  have m : localEvent B (s ∪ t) := fun ω η e v =>
    ⟨a _ _ (fun i hi => e i (mem_union_left _ hi)) v.1,
     h _ _ (fun i hi => e i (mem_union_right _ hi)) v.2⟩
  have g := spliceLawAll p s (bit B) ⟨_,bitDep m⟩
  let A := {u | E (config p u)}
  have ma : MeasurableSet A := finiteEvent p s E a
  have l : A.indicator (fun _ => c) ≤ mixMean p s (bit B) := by
    intro u
    by_cases r : u ∈ A
    · rw [Set.indicator_of_mem r]
      apply (k _ r).trans
      rw [← bitMean p (spliceEvent h s (config p u))]
      unfold meanAt mixMean
      apply le_of_eq
      congr 1
      funext v
      have e : E (splice s (config p u) (config p v)) :=
        a _ _ (fun i hi => by simp [splice,hi]) r
      by_cases q : P (splice s (config p u) (config p v)) <;>
        simp [evalAt,mixed,bit,B,e,q]
    · rw [Set.indicator_of_notMem r]
      exact integral_nonneg (fun v => Int.cast_nonneg.mpr ((bitBinary B) _).1)
  have z := integral_mono ((integrable_const _).indicator ma) g.2.2.1 l
  rw [integral_indicator ma,setIntegral_const,smul_eq_mul,g.2.2.2] at z
  rw [← bitMean p m]
  exact z
#print axioms stopCell
end
end Ant.Site
