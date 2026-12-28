import WalkZero
import AxialCont
open Axis Real Filter Topology AntAbe
noncomputable section
namespace Press
def b (p : ℝ) := log ((1-p)/p)
def obj (t p : ℝ) := b p - t*Axis.inverse p
def values (t : ℝ) := (obj t) '' (Set.Ioo 0 pc)
def P (t : ℝ) := sSup (values t)
variable {p t u : ℝ}
theorem inside (h : p ∈ Set.Ioo 0 pc) : p < 1 := h.2.trans_le pc_bounds.2
theorem sample : (1/24:ℝ) ∈ Set.Ioo 0 pc :=
  ⟨by norm_num,by linarith [pc_bounds.1]⟩
theorem one (h : p ∈ Set.Ioo 0 pc) :
    obj 1 p = Walk.gap ⟨p,h.1,inside h⟩ := by
  simp [obj,Walk.gap,b,Axis.inverse,h.1,inside h]
theorem decr (h : p ∈ Set.Ioo 0 pc) (htu : t ≤ u) : obj u p ≤ obj t p := by
  have hz : 0 ≤ Axis.inverse p := by
    rw [Axis.inverse,dif_pos ⟨h.1,inside h⟩]
    exact zeta_nn _
  unfold obj
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right htu hz) _
theorem cap (h : p ∈ Set.Ioo 0 pc) (ht : 1 ≤ t) : obj t p ≤ b p :=
  (decr h (show 0 ≤ t by linarith)).trans (by simp [obj])
theorem bounded (ht : 1 ≤ t) : BddAbove (values t) := by
  refine ⟨24,?_⟩
  rintro _ ⟨p,h,rfl⟩
  rcases le_total p (1/24) with hp|hp
  · apply (decr h ht).trans
    rw [one h]
    exact (Walk.squeeze _ hp).2.trans (by dsimp; linarith)
  apply (cap h ht).trans
  have hp' := h.1
  have hu := sub_pos.mpr (inside h)
  apply (log_le_sub_one_of_pos (div_pos hu hp')).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp']
  linarith
theorem leP (h : p ∈ Set.Ioo 0 pc) (ht : 1 ≤ t) : obj t p ≤ P t :=
  le_csSup (bounded ht) ⟨p,h,rfl⟩
theorem anti (ht : 1 ≤ t) (hu : t ≤ u) : P u ≤ P t := by
  refine csSup_le (show (values u).Nonempty from ⟨_,1/24,sample,rfl⟩) ?_
  rintro _ ⟨p,h,rfl⟩
  exact (decr h hu).trans (leP h ht)
theorem pos : 0 < P 1 := by
  apply lt_of_lt_of_le _ (leP sample le_rfl)
  rw [one sample]
  exact (Walk.squeeze _ le_rfl).1
theorem level {a : ℝ} (ha : a < P 1) :
    ∃ p ∈ Set.Ioo 0 pc, a < obj 1 p := by
  obtain ⟨_,⟨p,h,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (show (values 1).Nonempty from
    ⟨_,1/24,sample,rfl⟩) ha
  exact ⟨p,h,hh⟩
theorem right : Tendsto P (𝓝[>] (1:ℝ)) (𝓝 (P 1)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨p,hp,h⟩ := level ha
    have hc : Continuous (fun t => obj t p) := by unfold obj; fun_prop
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hc.continuousAt.eventually (lt_mem_nhds h))] with t ht hh
    exact lt_of_lt_of_le hh (leP hp (show 1 < t from ht).le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact lt_of_le_of_lt (anti le_rfl (show 1 < t from ht).le) ha
end Press
#print axioms Press.pos
#print axioms Press.right
