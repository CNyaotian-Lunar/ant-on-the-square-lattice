import CompareW
open Filter Topology AntW AntPair AntRoot AntAbe
namespace AntUpper
variable {R : ℕ → ℕ} {c : ℝ}
theorem relaxed_limit (hc : 1/4 < c) (hc1 : c < 1) (ha : Abe c)
    (h : Tendsto (root (value R)) atTop (𝓝 (rate c))) :
    Tendsto (root (fun n => W n (R n))) atTop (𝓝 (rate c)) := by
  have hc0 : 0 < c := by linarith
  have lo := uniform_lower R hc ha
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, hyc⟩ := exists_between (max_lt ht (rate_pos hc0 hc1))
    have hy0 := (le_max_right _ _).trans_lt hy
    let d := 1 / (1 + y)
    have hd : c < d := by
      have := (lt_div_iff₀ hc0).mp hyc
      exact (lt_div_iff₀ (by linarith : 0 < 1+y)).mpr (by linarith)
    have hd1 : d < 1 := (div_lt_iff₀ (by linarith : 0 < 1+y)).mpr (by linarith)
    have he : rate d = y := by
      unfold rate d
      field_simp
      ring
    obtain ⟨D,hD,h⟩ := lo d hd hd1
    have ht' : t < rate d := he.symm ▸ (le_max_left _ _).trans_lt hy
    filter_upwards [h, (geomRoot hD (rate_pos (hc0.trans hd) hd1)).eventually_const_lt ht']
      with n hn htn
    exact htn.trans_le (Real.rpow_le_rpow
      (mul_nonneg hD.le (pow_nonneg (rate_pos (hc0.trans hd) hd1).le n)) hn (by positivity))
  intro t ht
  filter_upwards [eventually_feasible hc0 hc1 h,h.eventually_lt_const ht] with n hn ht'
  obtain ⟨_,q,he,hq,_⟩ := attained n (R n)
  have hp : 0 ≤ W n (R n) := by rw [he]; exact_mod_cast hq.le
  exact lt_of_le_of_lt (Real.rpow_le_rpow hp (relaxed hn) (by positivity)) ht'

theorem exact_iff (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW) (R : ℕ → ℕ) :
    Tendsto (root (value R)) atTop (𝓝 ((1-pc)/pc)) ↔
      Tendsto (fun n => (R n:ℝ)/n) atTop atTop := by
  have hc : 1/4 < pc := by linarith [pc_bounds.1]
  have hu := strict pc_pos pc_bounds.2 hr
  exact ⟨fun h => (actual_W ha hv hr R).mp (relaxed_limit hc hu ha h),
    fun h => limit_of_abe h hc hu (AntVolume.pc_centroid hv) ha⟩

theorem feasible_limit_iff (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW) (R : ℕ → ℕ) :
    ((∀ᶠ n in atTop, (potentials n (R n)).Nonempty) ∧
      Tendsto (root (value R)) atTop (𝓝 ((1-pc)/pc))) ↔ Growth R := by
  refine ⟨fun h => (exact_iff ha hv hr R).mp h.2,fun h => ⟨?_,(exact_iff ha hv hr R).mpr h⟩⟩
  exact (large h).mono fun _ hn => AntPot.exists_iff.mpr hn
#print axioms eventually_feasible
#print axioms relaxed
#print axioms uniform_lower
#print axioms exact_iff
#print axioms feasible_limit_iff
end AntUpper
