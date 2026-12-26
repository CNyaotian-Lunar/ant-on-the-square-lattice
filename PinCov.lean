import Pin
namespace Ant.Site
open MeasureTheory
noncomputable section
def joint (p : unitInterval) (f g : Field) :=
  meanAt p (fun ω => f ω*g ω) - meanAt p f * meanAt p g
def rising (g : Field) := ∀ x ω, pin g x false ω ≤ pin g x true ω
def binaryF (f : Field) := ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1

theorem meanMono (p : unitInterval) {f g : Field} (hf : cyl f) (hg : cyl g)
    (le : ∀ ω, f ω ≤ g ω) : meanAt p f ≤ meanAt p g :=
  integral_mono (evalInt p hf) (evalInt p hg) (fun _ => Int.cast_le.mpr (le _))

theorem influence (p : unitInterval) (x : Point) {g : Field} (hg : cyl g) :
    covAt p g x = p.val*(1-p.val) * (meanAt p (pin g x true) - meanAt p (pin g x false)) := by
  have e : pin (litAt x g) x false = mono [] 0 := by
    funext ω; simp [pin,litAt,put,mono]
  have t : pin (litAt x g) x true = pin g x true := by
    funext ω; simp [pin,litAt,put]
  rw [covAt,meanPin p x (litC x hg),e,t,monoEval,meanPin p x hg]
  push_cast
  ring

theorem influenceNonneg (p : unitInterval) (x : Point) {g : Field}
    (hg : cyl g) (h : rising g) : 0 ≤ covAt p g x := by
  rw [influence p x hg]
  exact mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2))
    (sub_nonneg.mpr (meanMono p (pinC hg _ _) (pinC hg _ _) (h x)))

theorem covPin (p : unitInterval) (x y : Point) {g : Field} (hg : cyl g) (e : y ≠ x) :
    covAt p g y = (1-p.val) * covAt p (pin g x false) y + p.val * covAt p (pin g x true) y := by
  have t (v : Bool) : pin (litAt y g) x v = litAt y (pin g x v) := by
    funext ω; simp [pin,litAt,put,e]
  unfold covAt
  rw [meanPin p x (litC y hg),t,t,meanPin p x hg]
  ring

theorem pinRising {g : Field} (h : rising g) (x : Point) (v : Bool) :
    rising (pin g x v) := by
  intro y ω
  by_cases e : y = x
  · subst y
    have t (b : Bool) : put (put ω x b) x v = put ω x v := by
      funext z; by_cases l : z = x <;> simp [put,l]
    simp [pin,t]
  · unfold pin
    rw [commutePut ω y x e,commutePut ω y x e]
    exact h y _
#print axioms influence
#print axioms pinRising
end
end Ant.Site
