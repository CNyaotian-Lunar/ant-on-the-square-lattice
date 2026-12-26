import Probe
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
theorem probeReads (p : unitInterval) {s : Finset Point} {f : Field} {q : Point → Field}
    (h : forces s f q) (hf : depends s.toList f)
    (hq : ∀ y ∈ s, depends s.toList (q y)) (pos : ∀ y ∈ s, ∀ ω, 0 ≤ q y ω) :
    Reads p s f (fun y => meanAt p (q y)) := by
  induction s using Finset.strongInductionOn generalizing f q with
  | _ s ih =>
    by_cases fixed : ∀ ω η, f ω = f η
    · apply Reads.leaf fixed
      intro y hy
      exact integral_nonneg (fun u => Int.cast_nonneg.mpr (pos y hy (config p u)))
    push_neg at fixed
    obtain ⟨ω,η,d⟩ := fixed
    obtain ⟨x,hx,t⟩ := forcedRoot h hf hq d
    have sub := erase_ssubset hx
    have step (b : Bool) := ih (s.erase x) sub (pinForces h x b) (pinLocal hf x b)
      (fun y hy => pinLocal (hq y (mem_erase.mp hy).2) x b)
      (fun y hy u => pos y (mem_erase.mp hy).2 (put u x b))
    refine Reads.node x hx ?_ _ _ ?_ (step false) (step true)
    · have e := integral_mono (integrable_const (μ := law) (1:ℝ))
        (evalInt p (show cyl (q x) from ⟨_,hq x hx⟩))
        (show (fun _ => (1:ℝ)) ≤ evalAt p (q x) from fun u => by
          simpa [evalAt] using (show (1:ℝ) ≤ (q x (config p u) : ℝ) by exact_mod_cast t (config p u)))
      simpa [meanAt] using e
    · intro y hy
      exact le_of_eq (meanPin p x ⟨_,hq y (mem_erase.mp hy).2⟩).symm
#print axioms probeReads
end
end Ant.Site
