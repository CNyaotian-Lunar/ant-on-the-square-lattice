import Detour
namespace Ant.Site.Grid
open Classical
noncomputable section
variable {B : Box} {b : Bool} {C : Point → Prop} {f : Point → ℤ}
variable {P Q : Point → Prop} {i j k : Point}
variable {A : Box}
open Finset
def big (n : ℕ) : Box := ⟨0,16*n,-1,17*n⟩
def small (n : ℕ) : Box := ⟨2*n,16*n,-1,17*n⟩
def spanBox (n : ℕ) : Box := ⟨2*n,30*n,0,17*n⟩
def lit (b : Bool) (ω : Env) (i : Point) := 0 ≤ i.2 ∧ ω i = b
def within (s : Finset Point) (b : Bool) (ω : Env) (i : Point) := i ∈ s ∧ ω i = b
variable {n : ℕ} {ω η : Env}
theorem asPath {s : Finset Point} (h : trail b (mask s b ω) i j) :
    Path b (within s b ω) i j := by
  induction h with
  | start a => exact .start (rawMark a)
  | more _ l e ih => exact ih.more l (rawMark e)
theorem toTrail {s : Finset Point} (h : Path b P i j)
    (a : ∀ z, P z → within s b ω z) : trail b (mask s b ω) i j := by
  have m (z) (e : P z) : mask s b ω z = b := by
    obtain ⟨k,l⟩ := a z e
    simp [mask,k,l]
  induction h with
  | start u => exact .start (m _ u)
  | more _ l u ih => exact ih.more l (m _ u)
theorem inner (n : ℕ) : Inner (small n) (big n) := by
  refine ⟨?_,rfl,rfl,rfl⟩
  intro i; simp only [inside,small,big]; omega
theorem soil (n : ℕ) (b : Bool) (ω : Env) : Ground (big n) (lit b ω) := by
  intro i _ h t; have := t.1; simp only [big] at h; omega
abbrev water (n : ℕ) (b : Bool) (ω : Env) := bottom (big n) b (lit b ω)
abbrev basin (n : ℕ) (b : Bool) (ω : Env) := inlet (small n) (big n) b (lit b ω)
abbrev coastLine (n : ℕ) (b : Bool) (ω : Env) := shore (big n) b (lit b ω)
abbrev sand (n : ℕ) (b : Bool) (ω : Env) := beach (small n) (big n) b (lit b ω)
def lag (n : ℕ) (b : Bool) (ω : Env) (z : Point) := water n b ω z ∧ ¬ basin n b ω z
theorem spanMem : i ∈ wide n ↔ inside (spanBox n) i := by
  simp only [wide,offBox,mem_product,mem_Icc,inside,spanBox]; push_cast; omega
theorem lagRim (h : rim (spanBox n) b (lag n b ω) i) : coastLine n b ω i := by
  obtain ⟨u,v,z,w,⟨a,c⟩,l⟩ := h
  have r : inside (small n) z := by
    have t := a.last.1; simp only [inside,spanBox,big,small] at *; omega
  have e : z.1 ≠ (big n).r := fun d => c (eastWet (inner n) (soil n b ω) r d a)
  have m : inside (small n) i := by
    have := linkNear l; simp only [inside,spanBox,big,small,near] at u r e this ⊢; omega
  refine ⟨(inner n).sub i m,?_,z,a.last.1,a,l⟩
  intro p
  apply v
  exact ⟨p,fun t => c (t.more (linkRev l) ⟨r,a⟩)⟩
#print axioms lagRim
end
end Ant.Site.Grid
