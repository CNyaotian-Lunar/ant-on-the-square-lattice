import AnnPower
namespace Ant.Site
open Finset
noncomputable section
def climbs (b : Bool) (f : Field) := ∀ i ω, pin f i (!b) ω ≤ pin f i b ω
theorem climbsPin {b : Bool} {f : Field} (h : climbs b f) (x : Point) (v : Bool) :
    climbs b (pin f x v) := by
  intro y ω
  by_cases e : y = x
  · subst y
    have t (a : Bool) : put (put ω x a) x v = put ω x v := by
      funext z; by_cases l : z = x <;> simp [put,l]
    simp [pin,t]
  · unfold pin
    rw [commutePut ω y x e,commutePut ω y x e]
    exact h y _
theorem harris (p : unitInterval) {s : Finset Point} {b : Bool} {f g : Field}
    (hf : depends s.toList f) (cg : cyl g) (a : climbs b f) (d : climbs b g) :
    0 ≤ joint p f g := by
  induction s using Finset.strongInductionOn generalizing f g with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with r|⟨x,hx⟩
    · subst s
      rw [fixedCov p (f := f) (fun ω η => hf ω η (by simp)) g]
    have cf : cyl f := ⟨_,hf⟩
    have step (v : Bool) := ih (s.erase x) (erase_ssubset hx) (pinLocal hf x v) (pinC cg x v)
      (climbsPin a x v) (climbsPin d x v)
    have m := mixMono p (step false) (step true)
    have j := meanMono p (pinC cf x (!b)) (pinC cf x b) (a x)
    have k := meanMono p (pinC cg x (!b)) (pinC cg x b) (d x)
    have t : 0 ≤ (meanAt p (pin f x true) - meanAt p (pin f x false)) *
        (meanAt p (pin g x true) - meanAt p (pin g x false)) := by
      cases b
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr j) (sub_nonpos.mpr k)
      · exact mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr k)
    have r := mul_nonneg (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) t
    unfold joint
    rw [meanPin p x (mulC cf cg),meanPin p x cf,meanPin p x cg]
    unfold mix joint at m
    have z (v : Bool) : pin (fun ω => f ω * g ω) x v = (fun ω => pin f x v ω * pin g x v ω) := rfl
    rw [z,z]
    linarith only [m,r]
#print axioms harris
end
end Ant.Site
