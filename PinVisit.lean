import ShellReads
namespace Ant.Site
open Finset
noncomputable section
def massB (p : unitInterval) (b : Bool) : ℝ := if b then p.val else 1-p.val
def hitShell (s : Finset Point) (b : Bool) (x : Point) (k : ℕ) (i : Point) (ω : Env) :=
  ∃ z, radius x z = k ∧ trail b (mask s b ω) z i
theorem hitLocal (s : Finset Point) (b : Bool) (x : Point) (k : ℕ) (i : Point) :
    localEvent (hitShell s b x k i) s := by
  intro ω η e
  have m : mask s b ω = mask s b η := by
    funext j; by_cases h : j ∈ s
    · simp [mask,h,e j h]
    · simp [mask,h]
  unfold hitShell
  rw [m]; exact id
theorem pinVisit (p : unitInterval) {s : Finset Point} (b : Bool) (x : Point) (k : ℕ)
    {i : Point} (hi : i ∈ s) :
    massB p b * prob p (visits s b x k i) = prob p (hitShell s b x k i) := by
  have yes : pin (bit (hitShell s b x k i)) i b = bit (visits s b x k i) := by
    funext ω
    have eq : mask s b (put ω i b) = put (mask s b ω) i b := by
      funext j; by_cases h : j = i
      · simp [h,mask,put,hi]
      · simp [mask,put,h]
    have a : hitShell s b x k i (put ω i b) ↔ visits s b x k i ω := by
      unfold hitShell visits
      rw [eq]
    by_cases w : visits s b x k i ω
    · simp [pin,bit,w,a.mpr w]
    · simp [pin,bit,w,mt a.mp w]
  have no : pin (bit (hitShell s b x k i)) i (!b) = mono [] 0 := by
    funext ω
    have a : ¬hitShell s b x k i (put ω i (!b)) := by
      rintro ⟨z,_,t⟩
      have e := t.last
      cases b <;> simp [mask,hi,put] at e
    simp [pin,bit,a,mono]
  rw [← bitMean p (hitLocal s b x k i),meanPin p i ⟨_,bitDep (hitLocal s b x k i)⟩]
  cases b <;> simp only [Bool.not_false,Bool.not_true] at no <;> simp [massB,yes,no,monoEval,bitMean p (visitLocal s _ x k i)]
#print axioms pinVisit
end
end Ant.Site
