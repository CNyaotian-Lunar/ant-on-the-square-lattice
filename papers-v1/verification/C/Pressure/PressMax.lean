import PressHalf
import PressBase
open Axis AntAbe Filter Topology Real
noncomputable section
namespace Press
def lo := min (1/24) (P 1 / 12)
def hi := 1 / (2 + P 1 / 4)
def J := Set.Icc lo hi
lemma lo_pos : 0 < lo := by have := pos; unfold lo; positivity
lemma hi_lt : hi < 1/2 := by
  have := pos
  unfold hi
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
theorem contains {t p : ℝ} (h : p ∈ Set.Ioo 0 pc) (ht : 1 ≤ t)
    (hp : P 1 / 2 < obj t p) : p ∈ J := by
  have hh := pos
  constructor
  · by_contra! hl
    have hy := (decr h ht)
    rw [one h] at hy
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hl
    have hw := (Walk.squeeze ⟨p,h.1,inside h⟩ ha.le).2
    dsimp at hw
    linarith
  · by_contra! hr
    have hq := h.1
    have hu := sub_pos.mpr (inside h)
    have hb := (cap h ht).trans (log_le_sub_one_of_pos (div_pos hu hq))
    have h' := (lt_sub_iff_add_lt.mp (hp.trans_le hb))
    rw [lt_div_iff₀ hq] at h'
    unfold hi at hr
    rw [div_lt_iff₀ (by positivity)] at hr
    nlinarith
theorem in_domain (ha : Abe pc) : J ⊆ Set.Ioo 0 pc :=
  fun _ hp => ⟨lo_pos.trans_le hp.1, (hp.2.trans_lt hi_lt).trans_le (pc_half ha)⟩
theorem compact_max (ha : Abe pc) {t : ℝ} (ht : 1 ≤ t) (hP : P 1 / 2 < P t) :
    (∃ p ∈ J, obj t p = P t) ∧
    ∀ p ∈ Set.Ioo 0 pc, obj t p = P t → p ∈ J := by
  obtain ⟨_,⟨x,hx,rfl⟩,hv⟩ := exists_lt_of_lt_csSup
    (show (values t).Nonempty from ⟨_,1/24,sample,rfl⟩) hP
  have hJ := contains hx ht hv
  have hc : ContinuousOn (obj t) J := by
    intro y hy
    have h := in_domain ha hy
    have hp := h.1
    have hu := inside h
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub _ (continuousAt_const.mul (Axis.cont y hp hu))
    exact ContinuousAt.log ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.ne')
      (div_pos (sub_pos.mpr hu) hp).ne'
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hJ⟩ hc
  refine ⟨⟨p,hp,le_antisymm (leP (in_domain ha hp) ht) ?_⟩,
    fun y hy e => contains hy ht (e.symm ▸ hP)⟩
  refine csSup_le (show (values t).Nonempty from ⟨_,x,hx,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  rcases le_or_gt (obj t y) (P 1 / 2) with h|h
  · exact h.trans (hv.le.trans (hm hJ))
  · exact hm (contains hy ht h)
theorem interior (ha : Abe pc) : ∃ p ∈ Set.Ioo 0 pc, obj 1 p = P 1 := by
  obtain ⟨p,hp,e⟩ := (compact_max ha le_rfl (by linarith [pos])).1
  exact ⟨p,in_domain ha hp,e⟩
theorem near_one (ha : Abe pc) : ∀ᶠ t in 𝓝[>] (1:ℝ),
    (∃ p ∈ J, obj t p = P t) ∧
    ∀ p ∈ Set.Ioo 0 pc, obj t p = P t → p ∈ J := by
  filter_upwards [self_mem_nhdsWithin,right.eventually
    (lt_mem_nhds (show P 1 / 2 < P 1 by linarith [pos]))] with t ht hv
  exact compact_max ha (show 1 < t from ht).le hv
end Press
#print axioms Press.interior
#print axioms Press.near_one
