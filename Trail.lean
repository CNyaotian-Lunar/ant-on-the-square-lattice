import ProbeReads
namespace Ant.Site
open Finset
noncomputable section
def link (b : Bool) (x y : Point) := if b then adj x y else near x y 1
theorem linkRev {b : Bool} {x y : Point} (h : link b x y) : link b y x := by
  cases b <;> simp only [link,Bool.false_eq_true,if_false,if_true,adj,near] at * <;> omega
theorem linkNear {b : Bool} {x y : Point} (h : link b x y) : near x y 1 := by
  cases b <;> simp only [link,Bool.false_eq_true,if_false,if_true,adj,near] at * <;> omega
inductive trail (b : Bool) (ω : Env) (x : Point) : Point → Prop
| start : ω x = b → trail b ω x x
| more {y z} : trail b ω x y → link b y z → ω z = b → trail b ω x z
variable {b : Bool} {ω η : Env} {x y z : Point}
theorem trail.last (h : trail b ω x y) : ω y = b := by
  cases h with
  | start a => exact a
  | more _ _ a => exact a
theorem trail.join (h : trail b ω x y) (t : trail b ω y z) : trail b ω x z := by
  induction t with
  | start => exact h
  | more _ l e ih => exact ih.more l e
theorem trail.rev (h : trail b ω x y) : trail b ω y x := by
  induction h with
  | start a => exact .start a
  | more t l e ih => exact (trail.more (.start e) (linkRev l) t.last).join ih
theorem trail.mono (h : trail b ω x y) (a : ∀ i, ω i = b → η i = b) : trail b η x y := by
  induction h with
  | start t => exact .start (a _ t)
  | more _ l e ih => exact ih.more l (a _ e)
def radius (x y : Point) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
theorem shellSplit (h : trail b ω x y) {k : ℕ} (hk : k ≤ radius x y) :
    ∃ z, radius x z = k ∧ trail b ω z x ∧ trail b ω z y := by
  induction h with
  | start a =>
    exact ⟨_,by symm; simpa [radius] using hk, .start a,.start a⟩
  | @more u v t l e ih =>
    by_cases a : k ≤ radius x u
    · obtain ⟨z,d,r,s⟩ := ih a
      exact ⟨z,d,r,s.more l e⟩
    · refine ⟨v,?_,(t.more l e).rev,.start e⟩
      have m := linkNear l
      unfold radius near at *
      omega
#print axioms shellSplit
end
end Ant.Site
