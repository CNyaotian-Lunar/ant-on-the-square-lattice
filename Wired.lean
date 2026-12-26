import TwoArms
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem spanLocal (b : Bool) (x : Point) (n : ℕ) (h : 0 < n) :
    localEvent (spans b x n) (block x n) := by
  cases b
  · have e : spans false x n = shade x (n+1) := by
      funext ω
      exact propext (unlitSpan ω x (n+1) (by omega))
    rw [e]
    exact reachLocal x (n+1)
  · cases n with
    | zero => omega
    | succ k =>
      have e : spans true x (k+1) = bright x k := by
        funext ω; exact propext (litSpan ω x k)
      rw [e]
      exact brightLocal x k
def wired (b : Bool) (x : Point) (n : ℕ) (ω : Env) :=
  spans b x (3*n) (splice (block x n) (fun _ => b) ω)
theorem wiredLocal (b : Bool) (x : Point) (n : ℕ) (h : 0 < n) :
    localEvent (wired b x n) (block x (3*n) \ block x n) := by
  intro ω η e
  apply spanLocal b x (3*n) (by omega)
  intro i hi
  by_cases z : i ∈ block x n
  · simp [splice,z]
  · simp [splice,z,e i (mem_sdiff.mpr ⟨hi,z⟩)]
theorem annulusBound (p : unitInterval) (b : Bool) (x : Point) (n : ℕ) (h : 0 < n) :
    prob p (spans b x (3*n)) ≤ prob p (spans b x n) * prob p (wired b x n) := by
  apply spliceBound p (block x n) _ _ (spanLocal b x (3*n) (by omega)) _ _
    (finiteEvent p _ _ (spanLocal b x n h)) (finiteEvent p _ _ (wiredLocal b x n h))
  intro u v e
  constructor
  · apply spanLocal b x n h (splice (block x n) (config p u) (config p v)) (config p u)
    · intro i hi; simp [splice,hi]
    · obtain ⟨y,t,r⟩ := e
      exact ⟨y,t,by omega⟩
  · refine spanMono ?_ e
    intro i
    by_cases a : i ∈ block x n <;> simp [splice,a]
#print axioms annulusBound
end
end Ant.Site
