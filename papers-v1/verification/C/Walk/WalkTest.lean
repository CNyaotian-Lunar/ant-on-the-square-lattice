import WalkZero
open Axis Filter Topology
noncomputable section
namespace Walk
def fromReal (p : ℝ) : Param :=
  if h : 0 < p ∧ p < 1 then ⟨p,h.1,h.2⟩ else ⟨1/2,by norm_num,by norm_num⟩
theorem source : Tendsto fromReal (𝓝[>] (0:ℝ)) (Filter.comap Param.p (𝓝[>] (0:ℝ))) := by
  apply tendsto_comap_iff.mpr
  apply tendsto_id.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with p hp hu
  have hh : 0 < p ∧ p < 1 := ⟨hp,hu⟩
  simp [Function.comp,fromReal,hh]
theorem real_limit : Tendsto (fun p => gap (fromReal p)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  at_zero.comp source
theorem nonvacuous : (Filter.comap Param.p (𝓝[>] (0:ℝ))).NeBot := source.neBot
end Walk
#print axioms Walk.real_limit
#print axioms Walk.nonvacuous
