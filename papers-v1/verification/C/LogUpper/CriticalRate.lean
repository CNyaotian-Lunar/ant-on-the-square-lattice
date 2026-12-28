import Upper12
open Axis AntTrial AntCycle AntAbe AntBK Filter Topology MeasureTheory Real
noncomputable section
namespace Press
def perc := {p : ℝ | ∃ (hp : 0 ≤ p) (hu : p ≤ 1),
  0 < (Q hp hu).real {w | (cluster w).Infinite}}
lemma inf_arm (q : Param) (r : ℕ) :
    (Q q.hp.le q.hu.le).real {w | (cluster w).Infinite} ≤ arm q r := by
  rw [arm,← cylinder_law q.hp.le q.hu.le]
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨a,⟨ho,ha⟩,hn⟩ := (show (cluster w).Infinite from hw).exists_notMem_finset (offsets r)
  have hc : Conn (fun i => w i = true) a 0 := by
    clear hn
    induction ha with
    | start => exact .stay ho
    | next _ h e ih => exact .step e (Axis.near_sym h) ih
  have hd : r ≤ Axis.dist 0 a := by rw [zerodist]; exact le_of_not_ge (mt in_box.mpr hn)
  obtain ⟨z,hz,g⟩ := Axis.cut 0 r hc.rev (by simp) hd
  exact ⟨z,hz,Conn.mono g (fun i t => ⟨in_box.mpr (by simpa using t.2),t.1⟩)⟩

lemma zero_perc (q : Param) (h : q.p ∈ perc) : zeta q = 0 := by
  obtain ⟨_,_,hp⟩ := h
  apply le_antisymm _ (zeta_nn q)
  by_contra! hz
  have he : exp (-zeta q) < 1 := exp_lt_one_iff.mpr (by linarith)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (exp_pos _).le he).const_mul 8
  rw [mul_zero] at ht
  apply hp.not_ge
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply ((inf_arm q n).trans (Axis.upper q n hn)).trans_eq
  dsimp only
  rw [pow_one,← exp_nat_mul]
  ring_nf

lemma pc_strict_pos : 0 < pc := by linarith [pc_bounds.1]
theorem critical_zero (hu : pc < 1) : Axis.inverse pc = 0 := by
  by_contra h
  have hg := (Axis.cont pc pc_strict_pos hu).eventually (isOpen_ne.mem_nhds h)
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp hg
  have h1 : 1 ∈ perc := ⟨zero_le_one,le_rfl,by rw [full _ full_inf]; norm_num⟩
  obtain ⟨p,hp,he⟩ := exists_lt_of_csInf_lt (s := perc) ⟨1,h1⟩
    (show pc < min (pc+δ) 1 from lt_min (by linarith) hu)
  have hl : pc ≤ p := csInf_le (show BddBelow perc from
    ⟨0,by rintro x ⟨hx,_,_⟩;exact hx⟩) hp
  have hpp := pc_strict_pos.trans_le hl
  have hpu := (lt_min_iff.mp he).2
  apply hδ (y := p)
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith [(lt_min_iff.mp he).1]
  rw [Axis.inverse,dif_pos ⟨hpp,hpu⟩]
  exact zero_perc ⟨p,hpp,hpu⟩ hp
theorem pc_budget {N R : ℕ} (hn : 1 ≤ N) (hr : N ≤ R) :
    wt N pc ≤ scale N R := by
  rcases pc_bounds.2.eq_or_lt with hu|hu
  · rw [wt,hu,sub_self,zero_div,zero_pow (by omega : N ≠ 0)]
    exact (exp_pos _).le
  have hc : ContinuousAt (fun p => wt N p * exp (-(R:ℝ)*Axis.inverse p)) pc := by
    apply ContinuousAt.mul
    · exact ((continuousAt_const.sub continuousAt_id).div continuousAt_id pc_strict_pos.ne').pow _
    exact Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul (Axis.cont pc pc_strict_pos hu))
  have hh := hc.continuousWithinAt (s := Set.Iio pc)
  have h : wt N pc * exp (-(R:ℝ)*Axis.inverse pc) ≤ scale N R := by
    apply le_of_tendsto hh
    filter_upwards [Ioo_mem_nhdsLT pc_strict_pos] with p hp
    exact power_budget hn hr hp
  simpa [critical_zero hu] using h
#print axioms pc_budget
end Press
