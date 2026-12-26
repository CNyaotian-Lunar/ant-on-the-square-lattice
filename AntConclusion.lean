import PairHook
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
variable {n : ℕ} {ω η : Env}
open MeasureTheory Ant.BV
theorem pairBound (p : unitInterval) (a : lowPort b n ω) :
    prob p (axisCross b (17*n) (18*n))/2 ≤ prob p (fun η => upperHook b n (sewn n b ω η)) := by
  let H := fun η => upperHook b n (sewn n b ω η)
  let R := fun η : Env => H (η ∘ reflectX n)
  obtain ⟨s,h⟩ := (hookLikely p b (2*n) (16*n) (17*n) true (((17*n:ℕ):ℤ)/2)).loc
  have g : localEvent H s := spliceEvent h (sight n b ω) ω
  have m : prob p H = prob p R := sameProb p (refInj n) g (pullLocal g _) (fun _ => Iff.rfl)
  have sub : {u | upright n b (config p u)} ⊆
      {u | H (config p u)} ∪ {u | R (config p u)} := fun _ t => pairHook a t
  have w := ((uprightBound p n b).trans (measureReal_mono sub (measure_ne_top _ _))).trans
    (measureReal_union_le _ _)
  change _ ≤ prob p H
  unfold prob at *
  linarith
def cell (b : Bool) (n : ℕ) (s : Finset Point) (ω : Env) :=
  ∃ ν, lowPort b n ν ∧ sight n b ν = s ∧ ∀ i ∈ s, ν i = ω i
theorem cellEq {s : Finset Point} (h : cell b n s ω) : sight n b ω = s := by
  obtain ⟨ν,_,r,t⟩ := h
  subst s
  exact (sightStable t).symm
theorem attached (b : Bool) : attachTop b := by
  intro n _
  obtain ⟨t,h⟩ := (hookLikely critMark b (2*n) (16*n) (17*n) true (((17*n:ℕ):ℤ)/2)).loc
  rw [mul_div_assoc]
  apply stopCover critMark (axisBox (16*n) (17*n)).powerset id (cell b n) h _ _ _
    (div_nonneg measureReal_nonneg (by norm_num))
  · rintro s _ ω ⟨ν,a,r,e⟩
    subst s
    have u : ∀ η, splice (id (sight n b ν)) ω η = sewn n b ν η := by
      intro η; funext i
      by_cases z : i ∈ sight n b ν
      · simp [sewn,splice,z,e i z]
      · simp [sewn,splice,z]
    simp only [u]
    exact pairBound critMark a
  · rintro s _ ω η e ⟨ν,a,r,t⟩
    exact ⟨ν,a,r,fun i m => (t i m).trans (e i m)⟩
  · exact fun _ _ _ _ _ u v => (cellEq u).symm.trans (cellEq v)
  · exact fun ω a => ⟨sight n b ω,mem_powerset.mpr (filter_subset _ _),ω,a,rfl,fun _ _ => rfl⟩
theorem antThreshold : HasSum Ant.BV.series Ant.Site.pc ∧
    Summable (fun n => |Ant.BV.series n|) := byAttach attached
#check antThreshold
#print axioms antThreshold
end
end Ant.Site.Grid
