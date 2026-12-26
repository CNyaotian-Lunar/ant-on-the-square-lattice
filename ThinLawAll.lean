import ThinBase
namespace Ant.Site
open MeasureTheory
noncomputable section
theorem thinLawAll (p q : unitInterval) (f : Field) (hf : cyl f) : ThinLaw p q f := by
  apply cylinderInduction _ (fun s b _ => thinMono p q s b) _ _ f hf
  · rintro f g ⟨a,b,c,d⟩ ⟨e,t,v,w⟩
    have r : evalAt (p*q) (fun ω => f ω + g ω) = fun u =>
        evalAt (p*q) f u + evalAt (p*q) g u := by funext u; simp [evalAt]
    have z (u : Marks) : inside p q (fun ω => f ω + g ω) u =
        fun y => inside p q f u y + inside p q g u y := by funext y; simp [inside]
    have j : innerMean p q (fun ω => f ω + g ω) =
        fun u => innerMean p q f u + innerMean p q g u := by
      funext u
      rw [innerMean,z,integral_add (b u) (t u)]
      rfl
    rw [ThinLaw,r,j]
    refine ⟨a.add e,fun u => ?_,c.add v,?_⟩
    · rw [z]; exact (b u).add (t u)
    · rw [integral_add c v,integral_add a e,d,w]
  · rintro f g ⟨a,b,c,d⟩ ⟨e,t,v,w⟩
    have r : evalAt (p*q) (fun ω => f ω - g ω) = fun u =>
        evalAt (p*q) f u - evalAt (p*q) g u := by funext u; simp [evalAt]
    have z (u : Marks) : inside p q (fun ω => f ω - g ω) u =
        fun y => inside p q f u y - inside p q g u y := by funext y; simp [inside]
    have j : innerMean p q (fun ω => f ω - g ω) =
        fun u => innerMean p q f u - innerMean p q g u := by
      funext u
      rw [innerMean,z,integral_sub (b u) (t u)]
      rfl
    rw [ThinLaw,r,j]
    refine ⟨a.sub e,fun u => ?_,c.sub v,?_⟩
    · rw [z]; exact (b u).sub (t u)
    · rw [integral_sub c v,integral_sub a e,d,w]

def allOff (q : unitInterval) (D : Finset Point) : Set Marks :=
  Set.pi (↑D : Set Point) (fun _ => Set.Ioi q)
theorem offMeas (q : unitInterval) (D : Finset Point) : MeasurableSet (allOff q D) :=
  (measurableSet_pi D.countable_toSet).mpr (.inl fun _ _ => measurableSet_Ioi)
theorem probOff (q : unitInterval) (D : Finset Point) :
    law.real (allOff q D) = (1-(q:ℝ))^D.card := by
  unfold Measure.real law allOff
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioi)]
  simp [unitInterval.volume_Ioi,ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr q.property.2)]
#print axioms thinLawAll
#print axioms probOff
end
end Ant.Site
