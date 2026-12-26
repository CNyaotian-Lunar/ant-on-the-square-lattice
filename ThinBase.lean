import BoxCriterion
namespace Ant.Site
open MeasureTheory
noncomputable section
def thin (ω η : Env) : Env := fun x => ω x && η x
def evalAt (p : unitInterval) (f : Field) (u : Marks) : ℝ := f (config p u)
def inside (p q : unitInterval) (f : Field) (u v : Marks) : ℝ :=
  f (thin (config p u) (config q v))
def innerMean (p q : unitInterval) (f : Field) (u : Marks) :=
  ∫ v, inside p q f u v ∂law
def ThinLaw (p q : unitInterval) (f : Field) : Prop :=
  Integrable (evalAt (p*q) f) law ∧ (∀ u, Integrable (inside p q f u) law) ∧
  Integrable (innerMean p q f) law ∧
  (∫ u, innerMean p q f u ∂law) = ∫ u, evalAt (p*q) f u ∂law

theorem thinMono (p q : unitInterval) (s : List Point) (b : ℤ) :
    ThinLaw p q (mono s b) := by
  let S := s.toFinset
  have e (r : unitInterval) (u : Marks) : lit (config r u) s = true ↔ u ∈ allOn r S := by
    simp [lit,config,List.all_eq_true,allOn,Set.mem_pi,S]
  have g (u v : Marks) : lit (thin (config p u) (config q v)) s = true ↔
      u ∈ allOn p S ∧ v ∈ allOn q S := by
    rw [← e,← e]
    simp [lit,List.all_eq_true,thin,forall_and]
  have a : evalAt (p*q) (mono s b) = (allOn (p*q) S).indicator (fun _ => (b:ℝ)) := by
    funext u
    by_cases h : u ∈ allOn (p*q) S <;> simp [evalAt,mono,e,h,Set.indicator]
  have d (u : Marks) : inside p q (mono s b) u =
      (allOn q S).indicator (fun _ => (allOn p S).indicator (fun _ => (b:ℝ)) u) := by
    funext v
    by_cases h : u ∈ allOn p S <;> by_cases j : v ∈ allOn q S <;>
      simp [inside,mono,g,h,j,Set.indicator]
  have k : innerMean p q (mono s b) =
      (allOn p S).indicator (fun _ => (q:ℝ)^S.card * b) := by
    funext u
    rw [innerMean,d,integral_indicator (measurableOn _ _),setIntegral_const,probOn,smul_eq_mul]
    by_cases h : u ∈ allOn p S <;> simp [Set.indicator,h]
  rw [ThinLaw,a,k]
  refine ⟨(integrable_const _).indicator (measurableOn _ _),?_,
    (integrable_const _).indicator (measurableOn _ _),?_⟩
  · intro u; rw [d]; exact (integrable_const _).indicator (measurableOn _ _)
  · rw [integral_indicator (measurableOn _ _),setIntegral_const,probOn,
      integral_indicator (measurableOn _ _),setIntegral_const,probOn,smul_eq_mul,smul_eq_mul]
    change _ = ((p:ℝ)*(q:ℝ))^S.card * b
    rw [mul_pow,mul_assoc]
#print axioms thinMono
end
end Ant.Site
