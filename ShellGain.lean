import BitVar
import SpanEquiv
namespace Ant.Site
open Finset
noncomputable section
def shellCost (q : unitInterval) (b : Bool) (N : ℕ) (K : ℝ) :=
  ∃ d : ℕ, ∀ i : Point, K * (2*(d:ℝ) + N*(prob q (spans b i d) / massB q b)) ≤ N
theorem shellGain {s : Finset Point} {P : Env → Prop} (h : localEvent P s)
    {b : Bool} {x : Point} {n N : ℕ} (a : 0 < N) (len : N ≤ n+1)
    (e : ∀ ω η, (spans b x n ω ↔ spans b x n η) → (P ω ↔ P η))
    (m : rising (bit P)) {p q : unitInterval} (w : massB p b ≤ massB q b)
    (pos : 0 < massB q b) {K : ℝ} (hk : 0 ≤ K) (c : shellCost q b N K) :
    VarianceGain p P (gain p P s) K := by
  have dep := bitDep h
  have masked (ω : Env) : bit P (mask s b ω) = bit P ω := by
    apply dep
    intro i hi
    simp [mask,mem_toList.mp hi]
  have d : ∀ ω η, (spans b x n (mask s b ω) ↔ spans b x n (mask s b η)) → bit P ω = bit P η := by
    intro ω η t
    rw [← masked ω,← masked η]
    have l := e _ _ t
    by_cases z : P (mask s b ω)
    · simp [bit,z,l.mp z]
    · simp [bit,z,mt l.mpr z]
  unfold VarianceGain gain
  rw [← bitVar p h]
  apply averaged a ⟨_,dep⟩ (bitBinary P) m (fun k i => prob p (visits s b x k i)) _ hk
  · obtain ⟨r,u⟩ := c
    intro i hi
    exact (mul_le_mul_of_nonneg_left (visitSum N r w hi pos) hk).trans (u i)
  · intro k kN
    exact shellReads p dep d (by have := mem_range.mp kN; omega)
#print axioms shellGain
end
end Ant.Site
