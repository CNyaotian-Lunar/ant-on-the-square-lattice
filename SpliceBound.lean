import Splicing
namespace Ant.Site
open MeasureTheory
noncomputable section
def localEvent (P : Env → Prop) (s : Finset Point) :=
  ∀ ω η, (∀ x ∈ s, ω x = η x) → P ω → P η

theorem spliceBound (p : unitInterval) (s t : Finset Point) (P : Env → Prop)
    (h : localEvent P t) (A B : Set Marks) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (sub : ∀ u v, P (splice s (config p u) (config p v)) → u ∈ A ∧ v ∈ B) :
    law.real {w | P (config p w)} ≤ law.real A * law.real B := by
  classical
  let f : Field := fun ω => if P ω then 1 else 0
  have cf : cyl f := by
    refine ⟨t.toList,?_⟩
    intro ω η e
    simp only [Finset.mem_toList] at e
    by_cases a : P ω
    · simp [f,a,h ω η e a]
    · simp [f,a,mt (h η ω (fun x hx => (e x hx).symm)) a]
  have a := spliceLawAll p s f cf
  have step : mixMean p s f ≤ A.indicator (fun _ => law.real B) := by
    intro u
    have d : mixed p s f u ≤ B.indicator (fun _ => A.indicator (fun _ => (1:ℝ)) u) := by
      intro v
      unfold mixed
      by_cases z : P (splice s (config p u) (config p v))
      · obtain ⟨l,r⟩ := sub u v z
        simp [f,z,l,r,Set.indicator]
      · simp only [f,if_neg z,Int.cast_zero]
        exact Set.indicator_nonneg (fun _ _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _) _
    have b := integral_mono (a.2.1 u) ((integrable_const _).indicator mb) d
    rw [integral_indicator mb,setIntegral_const,smul_eq_mul] at b
    unfold mixMean
    by_cases z : u ∈ A <;> simpa [Set.indicator,z] using b
  have g := integral_mono a.2.2.1 ((integrable_const _).indicator ma) step
  have e : evalAt p f = {w | P (config p w)}.indicator (fun _ => (1:ℝ)) := by
    funext w
    by_cases l : P (config p w) <;> simp [evalAt,f,Set.indicator,l]
  rw [a.2.2.2,e,integral_indicator (finiteEvent p t P h),setIntegral_const,
    smul_eq_mul,mul_one,integral_indicator ma,setIntegral_const,smul_eq_mul] at g
  exact g
#print axioms spliceBound
end
end Ant.Site
