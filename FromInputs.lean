import RSum
open Filter Topology
namespace Ant.BV
noncomputable section
theorem ps_eq (a : ℕ → ℝ) (n : ℕ) : ps a n = ∑ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp [ps]
  | succ n ih => rw [ps,ih,Finset.sum_range_succ]

theorem sumFromInputs (c : ℝ) (a b : ℕ → ℝ)
    (inputs : Inputs (fun q : ℚ => (q : ℝ)) c a b) :
    HasSum series c ∧ Summable (fun n => |series n|) := by
  obtain ⟨e,L,h⟩ := conditional (fun q : ℚ => (q : ℝ)) Rat.cast_add realComplete realDense c a b inputs
  have hm : Tendsto (fun n => ∑ i ∈ Finset.range n, |series i|) atTop (𝓝 L) := by
    simp only [mass_eq]
    exact asLimit h
  have hs : Summable (fun n => |series n|) := by
    apply summable_of_sum_range_le (c := L) (fun _ => abs_nonneg _)
    exact fun n => ge_of_tendsto hm (eventually_atTop.2 ⟨n,fun k hk =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => abs_nonneg _)⟩)
  refine ⟨?_,hs⟩
  have hn : Summable (fun n => ‖series n‖) := by simpa only [Real.norm_eq_abs] using hs
  apply (hasSum_iff_tendsto_nat_of_summable_norm hn).mpr
  simp only [sum_eq]
  exact asLimit e
#print axioms sumFromInputs
end
end Ant.BV
