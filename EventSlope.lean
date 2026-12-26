import Russo
namespace Ant.Site
open MeasureTheory Real Finset
noncomputable section
open Classical in
def bit (P : Env → Prop) : Field := fun ω => if P ω then 1 else 0
def prob (p : unitInterval) (P : Env → Prop) := law.real {u | P (config p u)}

theorem bitDep {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    depends s.toList (bit P) := by
  intro ω η e
  simp only [mem_toList] at e
  by_cases t : P ω
  · simp [bit,t,h ω η e t]
  · simp [bit,t,mt (h η ω (fun i hi => (e i hi).symm)) t]

theorem bitMean (p : unitInterval) {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    meanAt p (bit P) = prob p P := by
  classical
  have e : evalAt p (bit P) = {u | P (config p u)}.indicator (fun _ => (1:ℝ)) := by
    funext u
    by_cases t : P (config p u) <;> simp [evalAt,bit,t,Set.indicator]
  rw [meanAt,e,integral_indicator (finiteEvent p s P h),setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem probLe (p : unitInterval) (P : Env → Prop) : prob p P ≤ 1 :=
  (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq measureReal_univ_eq_one

def gain (p : unitInterval) (P : Env → Prop) (s : Finset Point) :=
  ∑ x ∈ s, covAt p (bit P) x

theorem profile {P : Env → Prop} {s : Finset Point} (h : localEvent P s) :
    ∃ F : ℝ → ℝ, (∀ p : unitInterval, F p.val = prob p P) ∧
      ContinuousOn F (Set.Icc 0 1) ∧
      ∀ p : unitInterval, ∃ d, HasDerivAt F d p.val ∧
        p.val*(1-p.val)*d = gain p P s := by
  obtain ⟨F,e,t⟩ := russo _ _ (bitDep h)
  refine ⟨F,fun p => (e p).trans (bitMean p h),?_,t⟩
  intro x hx
  obtain ⟨d,u,_⟩ := t ⟨x,hx⟩
  exact u.continuousAt.continuousWithinAt

theorem openSlope {P : Env → Prop} {s : Finset Point} (h : localEvent P s)
    (K : ℝ) (z : ∀ r : unitInterval, 0 < r.val → r.val < pc →
      K * prob r P * (r.val * (1-r.val)) ≤ gain r P s)
    (p : unitInterval) (hp : 0 < p.val) (lt : p.val < pc) :
    prob p P ≤ exp (-(K * (pc-p.val))) := by
  obtain ⟨F,e,c,t⟩ := profile h
  rw [← e p]
  apply expBound lt (c.mono (Set.Icc_subset_Icc p.property.1 pcSpec.2.1))
  · exact (e ⟨pc,pcSpec.1,pcSpec.2.1⟩).trans_le (probLe _ _)
  intro u hu
  have a := hp.trans hu.1
  have b := hu.2.trans_le pcSpec.2.1
  let r : unitInterval := ⟨u,a.le,b.le⟩
  obtain ⟨d,v,w⟩ := t r
  refine ⟨d,v,?_⟩
  change K * F r.val ≤ d
  rw [e]
  apply le_of_mul_le_mul_right _ (mul_pos a (sub_pos.mpr b))
  exact (z r a hu.2).trans_eq (w.symm.trans (mul_comm _ _))
#print axioms openSlope
end
end Ant.Site
