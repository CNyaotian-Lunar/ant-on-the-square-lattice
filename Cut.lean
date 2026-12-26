import RBridge
namespace Ant.Site
noncomputable section
def positivityCut (θ : ℝ → ℝ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 0 < θ p}

theorem cutSpec (θ : ℝ → ℝ) (one : 0 < θ 1)
    (mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → θ x ≤ θ y) :
    0 ≤ positivityCut θ ∧ positivityCut θ ≤ 1 ∧
    (∀ p : ℝ, 0 ≤ p → p < positivityCut θ → ¬ 0 < θ p) ∧
    (∀ p : ℝ, positivityCut θ < p → p ≤ 1 → 0 < θ p) := by
  let S := {p : ℝ | 0 ≤ p ∧ p ≤ 1 ∧ 0 < θ p}
  have mem : (1 : ℝ) ∈ S := ⟨zero_le_one,le_rfl,one⟩
  have ne : S.Nonempty := ⟨1,mem⟩
  have b : BddBelow S := ⟨0,fun _ h => h.1⟩
  have lo : 0 ≤ sInf S := le_csInf ne (fun _ h => h.1)
  have hi : sInf S ≤ 1 := csInf_le b mem
  refine ⟨lo,hi,?_,?_⟩
  · intro p hp l t
    have m : p ∈ S := ⟨hp,le_trans (le_of_lt l) hi,t⟩
    exact not_le_of_gt l (csInf_le b m)
  · intro p l hp
    by_contra bad
    have k : p ≤ sInf S := by
      apply le_csInf ne
      intro q hq
      exact le_of_not_gt (fun e => bad (lt_of_lt_of_le hq.2.2
        (mono q p hq.1 (le_of_lt e) hp)))
    exact not_le_of_gt l k
#print axioms cutSpec
end
end Ant.Site
