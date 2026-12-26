import RBridge
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

open Filter Topology
namespace Ant.BV
noncomputable section
def series (n : ℕ) : ℝ := (term (n+1) : ℝ)

theorem sum_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, series i = (signedPartial n : ℝ) := by
  induction n with
  | zero => simp [signedPartial]
  | succ n ih => rw [Finset.sum_range_succ,ih,signedPartial,Rat.cast_add]; rfl

theorem mass_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, |series i| = massThrough (fun q : ℚ => (q : ℝ)) n := by
  induction n with
  | zero => simp [massThrough]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,massThrough]
    unfold series mag
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]

theorem asLimit {f : ℕ → ℝ} {x : ℝ} (h : tends f x) : Tendsto f atTop (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨N,H⟩ := h (x-y) (sub_pos.mpr hy)
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    simpa only [sub_sub_cancel] using (H n hn).1
  · intro y hy
    obtain ⟨N,H⟩ := h (y-x) (sub_pos.mpr hy)
    refine eventually_atTop.2 ⟨N,fun n hn => ?_⟩
    simpa only [add_sub_cancel] using (H n hn).2

theorem sumFromWindows (c : ℝ) (a b : ℕ → ℝ) (ha : windows a) (hb : windows b)
    (spec : ∀ n s, represents (n+1) s →
      (area s 0 : ℝ) = c + err a n - err b n) :
    HasSum series c ∧ Summable (fun n => |series n|) := by
  obtain ⟨e,L,h⟩ := realWindows c a b ha hb spec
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
#print axioms sumFromWindows
end
end Ant.BV
