import MajorFace
open AntW AntTrial AntMean AntConstruct AntFace AntAbe MeasureTheory Filter Topology
noncomputable section
namespace AntClosed
open scoped Classical
variable {w : World} {C k : ℝ} {M : ℕ} {μ : Measure World}

lemma errPoint (hk : 0 < k) (ha : (active w 0).Finite) (M : ℕ) :
    (truncPsi M w - psi w)^2 ≤ major k w * Real.exp (-(k/2)*M) := by
  by_cases hg : Good w M
  · have h : 0 ≤ major k w := (spPos _ _ _).trans (oneTerm ha k 0)
    rw [truncPsi,if_pos hg,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  let s := ha.toFinset
  have he : active w 0 = ↑s := by simp [s]
  have hm : M < s.card := lt_of_not_ge (fun h => hg ⟨s,he,h⟩)
  cases hc : s.card with
  | zero => omega
  | succ n =>
    have hb : w ∈ badFace n := by
      rintro ⟨t,ht,hc'⟩
      have : s = t := Finset.coe_injective (he.symm.trans ht)
      subst t
      omega
    have h := oneTerm ha k (n+1)
    rw [spike,Set.indicator_of_mem hb] at h
    have hp : |psi w| ≤ (n:ℝ)+2 := by
      have hh := boundPsi (show Good w (n+1) from ⟨s,he,hc.le⟩)
      push_cast at hh
      linarith
    rw [truncPsi,if_neg hg,zero_sub,neg_sq,neg_mul,Real.exp_neg,← div_eq_mul_inv,
      le_div_iff₀ (Real.exp_pos _),← sq_abs]
    apply le_trans _ h
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 2)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast (show M ≤ n by omega))
        (by positivity))) (by positivity) (by positivity)
lemma measT (M : ℕ) : Measurable (truncPsi M) := by
  obtain ⟨W,_,F,h⟩ := cylinder M
  rw [h]
  exact (measurable_of_finite F).comp (show Measurable (restrictW W) from
    measurable_pi_lambda _ (fun z => measurable_pi_apply z.val))
lemma measPsi : Measurable psi := by
  apply measurable_of_tendsto_metrizable measT
  rw [tendsto_pi_nhds]
  intro w
  apply tendsto_const_nhds.congr'
  by_cases ha : (active w 0).Finite
  · filter_upwards [eventually_ge_atTop ha.toFinset.card] with M hm
    exact (if_pos (show Good w M from ⟨ha.toFinset,by simp,hm⟩)).symm
  · exact Eventually.of_forall fun M => by simp [truncPsi,psi,ha]
#print axioms errPoint
end AntClosed
