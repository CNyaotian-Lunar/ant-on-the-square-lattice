import BandSplit
namespace Ant.Site
open Finset MeasureTheory
noncomputable section
attribute [local irreducible] meshAt
theorem bandRate (p : unitInterval) (b : Bool) {n : ℕ} (hn : 0 < n) :
    prob p (band b origin (20*n)) ≤ (6561 * prob p (band b origin n))^2 := by
  let U := ⋃ z ∈ mesh n, {u | band b z n (config p u)}
  have m : MeasurableSet U := Finset.measurableSet_biUnion _
    (fun z _ => finiteEvent p _ _ (bandLocal b z hn))
  have e : law.real U ≤ 6561 * prob p (band b origin n) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    calc
      _ = ∑ _z ∈ mesh n, prob p (band b origin n) := by
        apply sum_congr rfl
        intro z _
        exact (bandProb p b z hn).symm
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        exact_mod_cast meshSize n
  rw [pow_two]
  apply le_trans _ (mul_self_le_mul_self measureReal_nonneg e)
  apply spliceBound p (block origin (30*n)) _ _ (bandLocal b origin (by omega)) _ _ m m
  have k (u : Marks) (a : covered b n (config p u)) : u ∈ U := by
    obtain ⟨z,q,t⟩ := a
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨q,t⟩⟩
  intro u v h
  exact And.imp (k u) (k v) (bandSplit hn h)
#print axioms bandRate
end
end Ant.Site
