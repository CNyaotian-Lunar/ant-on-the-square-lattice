import AbeJoin
import VolCentroid
import AbeActual
open Filter Topology AntW AntPair AntRoot AntAbe
namespace AntUpper
variable {R : ℕ → ℕ} {c : ℝ} {n D : ℕ}

theorem eventually_feasible (hc : 0 < c) (hu : c < 1)
    (h : Tendsto (root (value R)) atTop (𝓝 (rate c))) :
    ∀ᶠ n in atTop, n ≤ R n := by
  filter_upwards [h.eventually_const_lt (rate_pos hc hu),eventually_gt_atTop (0:ℕ)] with n hn hp
  by_contra he
  have hz : potentials n (R n) = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp (fun hne => he (AntPot.exists_iff.mp hne))
  rw [root,value,hz,Real.sInf_empty,Real.zero_rpow (by positivity : (1:ℝ)/n ≠ 0)] at hn
  exact (lt_irrefl _) hn

theorem relaxed (hd : n ≤ D) : W n D ≤ sInf (potentials n D) := by
  obtain ⟨x,q,hx,_,he,hm⟩ := AntMin.potential hd
  obtain ⟨_,_,_,_,_,hle,_⟩ := attained n D
  refine (hle x).trans ?_
  have hv := vanish hx 1
  simp only [output,weighted,Finset.sum_range_succ,inv_one,one_pow,one_mul] at hv
  rw [energy,hm,← he,add_eq_right.mp hv,mul_zero,add_zero]

theorem uniform_lower (R : ℕ → ℕ) (hc : 1/4 < c) (ha : Abe c) :
    ∀ d : ℝ, c < d → d < 1 → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n in atTop, K * rate d ^ n ≤ W n (R n) := by
  have hmin (m : ℕ) : ∃ x : Col m (R m) → ℝ, energy x = W m (R m) := by
    obtain ⟨x,_,_,_,hx,_⟩ := attained m (R m)
    exact ⟨fun s => x s,hx⟩
  choose x hx using hmin
  let Q := fun n j => layer j (x n)
  have hs : AntP1.Super Q c := by
    intro d hd hu
    obtain ⟨K,hK,h⟩ := all_outputs (by linarith : 0 ≤ c) ha hd hu
    refine ⟨K,hK,Eventually.of_forall fun n => ?_⟩
    have hl := h n (R n) (x n)
    rw [output,weighted,Finset.sum_range_succ,add_comm] at hl
    simpa only [rate,inv_div,AntP1.energy,AntP1.odds,Q] using hl
  have hq := AntP1.lower hc (Q:=Q) (fun n j => layerPos (x n) j) hs
  intro d hd hu
  obtain ⟨K,hK,h⟩ := hq d hd hu
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  rw [← hx n]; exact hn
end AntUpper
