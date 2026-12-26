import FillTrace
namespace Ant.Site
open Finset
noncomputable section
theorem traceFrom {s : Finset Point} {b : Bool} {ω : Env} {x y : Point}
    (h : trail b (mask s b ω) x y) :
    traceOn (fun i => i ∈ s ∧ trail b (mask s b ω) x i) (link b) x y := by
  have k {i} (a : mask s b ω i = b) : i ∈ s := by
    by_contra u; cases b <;> simp [mask,u] at a
  induction h with
  | start a => exact .start ⟨k a,.start a⟩
  | more t l e ih => exact ih.more l ⟨k e,t.more l e⟩
theorem trailExpand {s t : Finset Point} {b : Bool} {ω : Env} {x y : Point}
    (h : trail b (mask s b ω) x y) (a : s ⊆ t) : trail b (mask t b ω) x y := by
  apply h.mono
  intro i
  by_cases k : i ∈ s
  · simp [mask,k,a k]
  · cases b <;> simp [mask,k]
theorem connectTrace {s t r : Finset Point} {b : Bool} {ω : Env} {x y d e : Point}
    (h : trail b (mask s b ω) x y) (g : trail b (mask t b ω) d e)
    (a : ∀ u ∈ s, d.1 ≤ u.1 ∧ u.1 ≤ e.1)
    (z : ∀ v ∈ t, x.2 ≤ v.2 ∧ v.2 ≤ y.2) (l : s ⊆ r) (m : t ⊆ r) :
    trail b (mask r b ω) x d := by
  obtain ⟨i,j,⟨_,p⟩,⟨_,q⟩,k⟩ := meetTrace (traceFrom h) (traceFrom g)
    (fun u w => a u w.1) (fun v w => z v w.1)
  have u := trailExpand p l
  have v := trailExpand q m
  rcases k with rfl|k
  · exact u.join v.rev
  · exact (u.more k v.last).join v.rev
#print axioms connectTrace
end
end Ant.Site
