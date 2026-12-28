import WalkRate
open Axis Real Filter Topology
noncomputable section
namespace Walk
def gap (q : Param) := log ((1-q.p)/q.p) - zeta q
theorem squeeze (q : Param) (hs : q.p ≤ 1/24) :
    0 < gap q ∧ gap q ≤ 3*q.p := by
  have hp := q.hp
  have h : 0 < 1-3*q.p := by linarith
  have hu := sub_pos.mpr q.hu
  refine ⟨sub_pos.mpr (Three.strict q hs),?_⟩
  unfold gap
  apply le_trans (sub_le_sub_left (small q hs) _)
  rw [Real.log_div hu.ne' hp.ne',Real.log_div h.ne' hp.ne',sub_sub_sub_cancel_right,
      ← Real.log_div hu.ne' h.ne']
  apply le_trans (Real.log_le_sub_one_of_pos (div_pos hu h))
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_left hs hp.le]

theorem limit {α : Type*} {l : Filter α} {q : α → Param}
    (h : Tendsto (fun i => (q i).p) l (𝓝 0)) :
    Tendsto (fun i => gap (q i)) l (𝓝 0) := by
  have he : ∀ᶠ i in l, 0 < gap (q i) ∧ gap (q i) ≤ 3*(q i).p := by
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/24))] with i hi
    exact squeeze _ hi.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i => 3*(q i).p) l (𝓝 0) by simpa using h.const_mul 3)
    (he.mono fun _ e => e.1.le) (he.mono fun _ e => e.2)

theorem at_zero : Tendsto gap (Filter.comap Param.p (𝓝[>] (0:ℝ))) (𝓝 0) :=
  limit (q:=id) (tendsto_comap.mono_right nhdsWithin_le_nhds)
end Walk
#print axioms Walk.paper
#print axioms Walk.upper
#print axioms Walk.at_zero
