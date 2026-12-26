import OneRSW
namespace Ant.Site
noncomputable section
def pullEnv (T : Point → Point) (f : Field) : Field := fun ω => f (ω ∘ T)
theorem relabel (p : unitInterval) {T : Point → Point} (inj : Function.Injective T)
    {f : Field} (h : cyl f) : meanAt p (pullEnv T f) = meanAt p f := by
  let P := fun g => cyl g ∧ cyl (pullEnv T g) ∧ meanAt p (pullEnv T g) = meanAt p g
  suffices t : P f from t.2.2
  apply cylinderInduction P _ _ _ f h
  · intro s v hs
    have m : pullEnv T (mono s v) = mono (s.map T) v := by
      funext ω
      unfold pullEnv mono lit
      rw [List.all_map]
    refine ⟨⟨_,monoDepends s v⟩,m.symm ▸ (show cyl (mono (s.map T) v) from ⟨_,monoDepends _ _⟩),?_⟩
    rw [m,monoEval,monoEval,List.toFinset_card_of_nodup hs,
      List.toFinset_card_of_nodup (hs.map inj),List.length_map]
  · rintro f g ⟨a,b,e⟩ ⟨c,d,t⟩
    refine ⟨sumC a c,sumC b d,?_⟩
    change meanAt p (fun ω => pullEnv T f ω + pullEnv T g ω) = _
    rw [meanadd p b d,meanadd p a c,e,t]
  · rintro f g ⟨a,b,e⟩ ⟨c,d,t⟩
    refine ⟨diffC a c,diffC b d,?_⟩
    change meanAt p (fun ω => pullEnv T f ω - pullEnv T g ω) = _
    rw [meansub p b d,meansub p a c,e,t]
theorem sameProb (p : unitInterval) {T : Point → Point} (inj : Function.Injective T)
    {P Q : Env → Prop} {s t : Finset Point} (h : localEvent P s) (g : localEvent Q t)
    (e : ∀ ω, P (ω ∘ T) ↔ Q ω) : prob p P = prob p Q := by
  have a : pullEnv T (bit P) = bit Q := by
    funext ω
    by_cases u : Q ω
    · simp [pullEnv,bit,u,(e ω).mpr u]
    · simp [pullEnv,bit,u,mt (e ω).mp u]
  rw [← bitMean p h,← bitMean p g,← relabel p inj ⟨_,bitDep h⟩,a]
#print axioms sameProb
end
end Ant.Site
