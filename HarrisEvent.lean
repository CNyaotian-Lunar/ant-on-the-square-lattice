import HarrisPair
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
structure Likely (p : unitInterval) (b : Bool) (P : Env → Prop) (c : ℝ) : Prop where
  loc : ∃ s, localEvent P s
  inc : ∀ i ω, P (put ω i (!b)) → P (put ω i b)
  pos : 0 ≤ c
  bound : c ≤ prob p P
theorem climbsBit {b : Bool} {P : Env → Prop}
    (h : ∀ i ω, P (put ω i (!b)) → P (put ω i b)) : climbs b (bit P) := by
  intro i ω
  by_cases a : P (put ω i (!b))
  · simp [pin,bit,a,h i ω a]
  · simp only [pin,bit,if_neg a]; split <;> decide
theorem Likely.both {p : unitInterval} {b : Bool} {P Q : Env → Prop} {c d : ℝ}
    (a : Likely p b P c) (l : Likely p b Q d) :
    Likely p b (fun ω => P ω ∧ Q ω) (c*d) := by
  obtain ⟨s,h⟩ := a.loc
  obtain ⟨t,g⟩ := l.loc
  have z : localEvent (fun ω => P ω ∧ Q ω) (s ∪ t) := by
    intro ω η e r
    exact ⟨h ω η (fun i hi => e i (mem_union_left _ hi)) r.1,
      g ω η (fun i hi => e i (mem_union_right _ hi)) r.2⟩
  refine ⟨⟨_,z⟩,fun i ω e => ⟨a.inc i ω e.1,l.inc i ω e.2⟩,mul_nonneg a.pos l.pos,?_⟩
  have w := harris p (bitDep h) ⟨_,bitDep g⟩ (climbsBit a.inc) (climbsBit l.inc)
  have e : (fun ω => bit P ω * bit Q ω) = bit (fun ω => P ω ∧ Q ω) := by
    funext ω
    by_cases u : P ω <;> by_cases v : Q ω <;> simp [bit,u,v]
  rw [joint,e,bitMean p z,bitMean p h,bitMean p g] at w
  exact (mul_le_mul a.bound l.bound l.pos measureReal_nonneg).trans (sub_nonneg.mp w)
#print axioms Likely.both
end
end Ant.Site
