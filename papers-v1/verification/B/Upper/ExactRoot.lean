import Tail
open AntW AntCut AntRoot AntPair Filter Topology
noncomputable section
namespace AntUpper
variable {R : ℕ → ℕ} {c : ℝ}

theorem eventuallyBelow (h : Growth R) (hc : 1/4 < c) (hc1 : c < 1)
    (ht : Centroid c) (t : ℝ) (htc : rate c < t) :
    ∀ᶠ n in atTop, root (value R) n < t := by
  have hc0 : 0 < c := by linarith
  have ht0 := (rate_pos hc0 hc1).trans htc
  have hsmall : 1 / (1+t) < c := by
    have := (div_lt_iff₀ hc0).mp htc
    exact (div_lt_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)
  obtain ⟨b,hb,hbc⟩ := exists_between (max_lt hc hsmall)
  have hbl := (le_max_left _ _).trans_lt hb
  have hb0 : 0 < b := by linarith
  have hbt : rate b < t := by
    have := (div_lt_iff₀ (by linarith : 0 < 1+t)).mp ((le_max_right _ _).trans_lt hb)
    exact (div_lt_iff₀ hb0).mpr (by linarith)
  obtain ⟨L,hL,hu⟩ := upper h hc1 ht b hbl hbc
  filter_upwards [nonnegative h,hu,
    (geomRoot hL (rate_pos hb0 (hbc.trans hc1))).eventually_lt_const hbt] with n hn he htn
  exact lt_of_le_of_lt (Real.rpow_le_rpow hn he (by positivity)) htn

theorem upperRoot (h : Growth R) (hc : 1/4 < c) (hc1 : c < 1) (ht : Centroid c) :
    limsup (root (value R)) atTop ≤ (1-c)/c := by
  have hn : ∀ᶠ n in atTop, 0 ≤ root (value R) n := by
    filter_upwards [nonnegative h] with n he
    exact Real.rpow_nonneg he _
  apply le_of_forall_gt_imp_ge_of_dense
  intro t hh
  exact limsup_le_of_le ((show IsBoundedUnder (· ≥ ·) atTop (root (value R)) from ⟨0,hn⟩).isCoboundedUnder_le)
    ((eventuallyBelow h hc hc1 ht t hh).mono (fun _ he => he.le))

def Crossing (R : ℕ → ℕ) (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → d < 1 → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n in atTop, ∀ x : Col n (R n) → ℝ, AntExact.Low x → K ≤ output (rate d) x

lemma vanish {n D : ℕ} {x : Col n D → ℝ} (hx : AntExact.Low x) (r : ℝ) :
    output r x = (r⁻¹)^n * layer n x := by
  rw [output,weighted,Finset.sum_range_succ]
  have hz : ∀ j ∈ Finset.range n, (r⁻¹)^j * layer j x = 0 := by
    intro j hj
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro e _
    split
    next he => rw [hx e (he ▸ Finset.mem_range.mp hj),sq,zero_mul]
    rfl
  rw [Finset.sum_eq_zero hz,zero_add]

theorem limitRoot (h : Growth R) (hc : 1/4 < c) (hc1 : c < 1) (ht : Centroid c)
    (hs : Crossing R c) : Tendsto (root (value R)) atTop (𝓝 ((1-c)/c)) := by
  apply squeeze (by norm_num : (0:ℝ) ≤ 1/4) hc hc1 _ (upper h hc1 ht)
  intro d hd hd1
  obtain ⟨K,hK,hcros⟩ := hs d hd hd1
  have hr := rate_pos (by linarith : 0 < d) hd1
  refine ⟨K,hK,?_⟩
  filter_upwards [large h,hcros] with n hn hh
  obtain ⟨x,q,hx,_,he,hm⟩ := AntMin.potential hn
  have hl := mul_le_mul_of_nonneg_right (hh x hx) (pow_nonneg hr.le n)
  rw [vanish hx,inv_pow,mul_comm _ (layer n x),mul_assoc,inv_mul_cancel₀ (pow_pos hr _).ne',mul_one] at hl
  rw [value,hm,← he]; exact hl
#print axioms upperRoot
#print axioms limitRoot
end AntUpper
