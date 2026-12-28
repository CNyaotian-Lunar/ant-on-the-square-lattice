import Grow
open AntW AntFlow AntConstruct
noncomputable section
namespace AntCut
variable {P s u : Shape} {p : Site} {k : ℕ}
def candidates (k : ℕ) (u : Shape) : Finset Shape :=
  ((grow k ∅ {0}).filter (fun P => P.card ≤ k)).biUnion fun P =>
    P.biUnion fun p => (boundary P).powerset.image fun B =>
      ((P ∪ view (-p) u).erase 0 ∪ B)
theorem count (k : ℕ) (u : Shape) :
    (candidates k u).card ≤ 16^k * (k * 2^(k*4)) := by
  let f := (grow k ∅ {0}).filter (fun P => P.card ≤ k)
  have h : f.card ≤ 16^k := (Finset.card_filter_le _ _).trans (growCard _ _ _)
  refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ f, k * 2^(k*4)) ?_ ?_)
  · apply Finset.sum_le_sum
    intro P hp
    have hc := (Finset.mem_filter.mp hp).2
    refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ P, 2^(k*4)) ?_ ?_)
    · apply Finset.sum_le_sum
      intro p _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by decide) ((bdCard _).trans (Nat.mul_le_mul_right _ hc))
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hc
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h

theorem active (hp : Rooted P) (hc : P.card ≤ k) (hx : p ∈ P) {r : ℝ}
    (h : alt s (fun t => if comp (insert 0 t) 0 = P ∧ view (-p) u ⊆ insert 0 t
      then r else 0) ≠ 0) : s ∈ candidates k u := by
  simp only [edgeInterval hp] at h
  obtain ⟨B,hb,he⟩ := survives h
  exact Finset.mem_biUnion.mpr ⟨P,Finset.mem_filter.mpr ⟨rootMem hp hc,hc⟩,
    Finset.mem_biUnion.mpr ⟨p,hx,Finset.mem_image.mpr ⟨B,hb,he.symm⟩⟩⟩
#print axioms count
#print axioms active
end AntCut
