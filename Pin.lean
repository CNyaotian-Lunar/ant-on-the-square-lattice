import GainCriterion
namespace Ant.Site
noncomputable section
def pin (f : Field) (x : Point) (v : Bool) : Field := fun ω => f (put ω x v)
theorem pinC {f : Field} (h : cyl f) (x : Point) (v : Bool) : cyl (pin f x v) := by
  obtain ⟨s,t⟩ := h
  refine ⟨s,?_⟩
  intro ω η e
  apply t
  intro y hy
  simp [put,e y hy]

theorem meanPin (p : unitInterval) (x : Point) {f : Field} (h : cyl f) :
    meanAt p f = (1-p.val)*meanAt p (pin f x false) + p.val*meanAt p (pin f x true) := by
  let P := fun g => cyl g ∧ meanAt p g =
    (1-p.val)*meanAt p (pin g x false) + p.val*meanAt p (pin g x true)
  suffices t : P f from t.2
  apply cylinderInduction P _ _ _ f h
  · intro s v hs
    refine ⟨⟨s,monoDepends s v⟩,?_⟩
    have e (b : Bool) : pin (mono s v) x b =
        mono (s.erase x) (if x ∈ s ∧ b = false then 0 else v) :=
      funext (fun ω => monoPut s v x b ω hs)
    rw [e,e,monoEval,monoEval,monoEval]
    by_cases hx : x ∈ s
    · have k : s.toFinset.card = (s.erase x).toFinset.card + 1 := by
        rw [List.toFinset_card_of_nodup hs,List.toFinset_card_of_nodup (hs.erase _),
          List.length_erase_of_mem hx]
        have := List.length_pos_of_mem hx
        omega
      simp [hx,k,pow_succ]
      ring
    · simp [hx,List.erase_of_not_mem hx]
      ring
  · rintro f g ⟨a,b⟩ ⟨c,d⟩
    refine ⟨sumC a c,?_⟩
    have e (v : Bool) : pin (fun ω => f ω + g ω) x v =
        fun ω => pin f x v ω + pin g x v ω := rfl
    rw [meanadd p a c,e,e,meanadd p (pinC a _ _) (pinC c _ _),
      meanadd p (pinC a _ _) (pinC c _ _),b,d]
    ring
  · rintro f g ⟨a,b⟩ ⟨c,d⟩
    refine ⟨diffC a c,?_⟩
    have e (v : Bool) : pin (fun ω => f ω - g ω) x v =
        fun ω => pin f x v ω - pin g x v ω := rfl
    rw [meansub p a c,e,e,meansub p (pinC a _ _) (pinC c _ _),
      meansub p (pinC a _ _) (pinC c _ _),b,d]
    ring
#print axioms meanPin
end
end Ant.Site
