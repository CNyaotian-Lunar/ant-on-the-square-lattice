import VisitSum
namespace Ant.Site
open Finset
noncomputable section
theorem bitBinary (P : Env → Prop) : binaryF (bit P) := by
  intro ω
  by_cases h : P ω <;> simp [bit,h]
theorem bitVar (p : unitInterval) {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    joint p (bit P) (bit P) = prob p P * (1 - prob p P) := by
  have e : (fun ω => bit P ω * bit P ω) = bit P := by
    funext ω; by_cases a : P ω <;> simp [bit,a]
  rw [joint,e,bitMean p h]
  ring
theorem negLocal {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    localEvent (fun ω => ¬P ω) s := by
  intro ω η e d a
  exact d (h η ω (fun i hi => (e i hi).symm) a)
theorem negGain (p : unitInterval) {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    prob p (fun ω => ¬P ω) = 1 - prob p P ∧ gain p (fun ω => ¬P ω) s = -gain p P s := by
  have e : bit (fun ω => ¬P ω) = fun ω => mono [] 1 ω - bit P ω := by
    funext ω; by_cases a : P ω <;> simp [bit,mono,lit,a]
  have u : cyl (mono [] 1) := ⟨[],fun _ _ _ => by simp [mono,lit]⟩
  have v : cyl (bit P) := ⟨_,bitDep h⟩
  constructor
  · rw [← bitMean p (negLocal h),e,meansub p u v,monoEval,bitMean p h]
    simp
  · unfold gain
    rw [e,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [covsub p u v,monoCov]
    simp
#print axioms negGain
end
end Ant.Site
