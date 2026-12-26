import EnergyGrowth
namespace Ant.Site
open Direction
noncomputable section
def jump (m : ℤ) (f : Field) (ω : Env) (d : Direction) :=
  m * (step d).1 * gate d ω + (f (move ω d) - f ω)
def localE (m : ℤ) (f : Field) (ω : Env) :=
  (jump m f ω east)^2 + (jump m f ω west)^2 +
  (jump m f ω north)^2 + (jump m f ω south)^2
theorem expansion (m : ℤ) (f : Field) (ω : Env) :
    localE m f ω = m^2 * sqStep ω +
      2*m*(crossTerm f ω + flux ω*f ω) +
      walk8 (fun w => f w*f w) ω + 8*(f ω*f ω) - 2*(f ω*walk8 f ω) := by
  have e (d : Direction) : gate d ω ^ 2 = gate d ω := by unfold gate; split <;> decide
  rw [show flux ω = gate west ω - gate east ω from rfl]
  simp only [localE,jump,step,sqStep,crossTerm,walk8,add_sq,mul_pow,e]
  ring

theorem localC (m : ℤ) {f : Field} (hf : cyl f) : cyl (localE m f) := by
  simp only [show localE m f = _ from funext (expansion m f)]
  exact diffC (sumC (sumC (sumC (scaleC _ stepC) (scaleC _ (sumC (crossC hf)
    (mulC fluxC hf)))) (walkC (mulC hf hf))) (scaleC _ (mulC hf hf)))
    (scaleC _ (mulC hf (walkC hf)))

theorem localMean (p : ℚ) (m : ℤ) {f : Field} (hf : cyl f) :
    expect p (localE m f) = 2 * energyQ p f m := by
  have a := scaleC (m^2) stepC
  have b := scaleC (2*m) (sumC (crossC hf) (mulC fluxC hf))
  have c := walkC (mulC hf hf)
  have d := scaleC 8 (mulC hf hf)
  have t := scaleC 2 (mulC hf (walkC hf))
  have g (k : Direction) : expect p (gate k) = p^2 := by
    have e : gate k = mono [origin,step k] 1 := by funext ω; simp [gate,mono,lit]
    rw [e,expectMono p _ _ (by cases k <;> decide)]
    simp [moment]
  have s : expect p sqStep = p^2+p^2 := by
    unfold sqStep
    rw [esum p (gateC east) (gateC west),g,g]
  rw [show localE m f = _ from funext (expansion m f),ediff p (sumC (sumC (sumC a b) c) d) t,
    esum p (sumC (sumC a b) c) d,esum p (sumC a b) c,esum p a b,
    escale p _ stepC,s,escale p _ (sumC (crossC hf) (mulC fluxC hf)),
    esum p (crossC hf) (mulC fluxC hf),crossE p hf,stationary p (mulC hf hf),
    escale p _ (mulC hf hf),escale p _ (mulC hf (walkC hf))]
  unfold energyQ pairQ
  push_cast
  ring
#print axioms localMean
end
end Ant.Site
