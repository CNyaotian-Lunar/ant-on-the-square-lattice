import AntConclusion
namespace Ant.Site.Paper
open MeasureTheory
noncomputable section
def Extended (f : Ant.Field) :=
  cyl f ∧ ∃ F : ℝ → ℝ, Continuous F ∧
    (∀ p : unitInterval, F p = meanAt p f) ∧ (∀ q : ℚ, F q = (expect q f : ℝ))
theorem extendsMean (f : Ant.Field) (h : cyl f) : Extended f := by
  apply cylinderInduction _ _ _ _ f h
  · intro s v d
    refine ⟨⟨s,monoDepends s v⟩,fun x => x^s.toFinset.card * (v:ℝ),by fun_prop,
      fun p => (monoEval _ _ _).symm,?_⟩
    intro q
    rw [expectMono q s v d]
    simp [moment,List.toFinset_card_of_nodup d,mul_comm]
  · rintro g k ⟨a,G,u,e,m⟩ ⟨b,K,v,r,s⟩
    refine ⟨sumC a b,fun x => G x + K x,u.add v,?_,?_⟩
    · intro p; simp only [e,r,meanadd p a b]
    · intro q; simp only [m,s,esum q a b,Rat.cast_add]
  · rintro g k ⟨a,G,u,e,m⟩ ⟨b,K,v,r,s⟩
    refine ⟨diffC a b,fun x => G x - K x,u.sub v,?_,?_⟩
    · intro p; simp only [e,r,meansub p a b]
    · intro q; simp only [m,s,ediff q a b,Rat.cast_sub]
def totalSq (n : ℕ) : Ant.Field := fun ω => worldSum ω n origin
theorem localSq (n : ℕ) : cyl (totalSq n) := by
  have a : totalSq n = sq n := by
    funext ω
    rw [totalSq,identify,show relative ω origin = ω from by funext y; simp [relative,origin]]
    simp [origin,pathSquares]
  rw [a]; exact sqC _
def M (n : ℕ) (p : ℝ) := Classical.choose (extendsMean _ (localSq n)).2 p / 8^n
theorem contM (n : ℕ) : Continuous (M n) :=
  (Classical.choose_spec (extendsMean _ (localSq n)).2).1.div_const _
theorem model (n : ℕ) (p : unitInterval) :
    M n p = (∫ u, (worldSum (config p u) n origin : ℝ) ∂law) / 8^n := by
  rw [M,(Classical.choose_spec (extendsMean _ (localSq n)).2).2.1 p]
  rfl
theorem rationalM (n : ℕ) (q : ℚ) : M n q = (msd q n : ℝ) := by
  rw [M,(Classical.choose_spec (extendsMean _ (localSq n)).2).2.2 q,worldMSD]
  push_cast; rfl
#print axioms rationalM
end
end Ant.Site.Paper
