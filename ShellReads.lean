import TrailForce
namespace Ant.Site
open Finset
noncomputable section
theorem visitLocal (s : Finset Point) (b : Bool) (x : Point) (k : ℕ) (i : Point) :
    localEvent (visits s b x k i) s := by
  intro ω η e
  have m : mask s b ω = mask s b η := by
    funext j; by_cases h : j ∈ s
    · simp [mask,h,e j h]
    · simp [mask,h]
  unfold visits
  rw [m]; exact id
theorem shellReads (p : unitInterval) {s : Finset Point} {b : Bool} {x : Point} {k n : ℕ}
    {f : Field} (hf : depends s.toList f)
    (e : ∀ ω η, (spans b x n (mask s b ω) ↔ spans b x n (mask s b η)) → f ω = f η)
    (hk : k ≤ n) : Reads p s f (fun i => prob p (visits s b x k i)) := by
  let q := fun i => bit (visits s b x k i)
  have m : (fun i => prob p (visits s b x k i)) = fun i => meanAt p (q i) :=
    funext fun i => (bitMean p (visitLocal s b x k i)).symm
  rw [m]
  refine probeReads p ?_ hf (fun i _ => bitDep (visitLocal s b x k i)) ?_
  · intro t _ ω η a d
    have ask : mustAsk s t b x k ω := by
      by_cases r : spans b x n (mask s b ω)
      · exact spanAsk hk a r (fun h => d (e _ _ (iff_of_true r h)))
      · have z : spans b x n (mask s b η) := by
          by_contra l
          exact d (e _ _ (iff_of_false r l))
        obtain ⟨i,hi,u⟩ := spanAsk hk (show agreesOff t η ω from fun j hj => (a j hj).symm) z r
        exact ⟨i,hi,fun v hv => u v (fun j hj => (a j hj).symm.trans (hv j hj))⟩
    obtain ⟨i,hi,u⟩ := ask
    exact ⟨i,hi,fun v hv => by simp [q,bit,u v hv]⟩
  · intro i _ ω
    simp only [q,bit]; split <;> decide
#print axioms shellReads
end
end Ant.Site
