import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Topology
namespace AntRoot

/-- The value at zero plays no role. -/
noncomputable def root (w : ℕ → ℝ) (n : ℕ) : ℝ := w n ^ (1 / (n : ℝ))

theorem geomRoot {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    Tendsto (root (fun n => C * r ^ n)) atTop (𝓝 r) := by
  have hc : Tendsto (fun n : ℕ => C ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hC.ne' (b := 0)).tendsto.comp
        tendsto_one_div_atTop_nhds_zero_nat
  have h := hc.mul (tendsto_const_nhds (x := r))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : (n : ℝ) ≠ 0 := by positivity
  simp only [root, Real.mul_rpow hC.le (pow_nonneg hr.le n),
    ← Real.rpow_natCast_mul hr.le, mul_one_div_cancel hnr, Real.rpow_one]

/-- An arbitrary fixed exponential penalty is absorbed into any prescribed base. -/
theorem absorb {R : ℕ → ℝ} (hR : Tendsto (fun n => R n / (n : ℝ)) atTop atTop)
    {k P r : ℝ} (hk : 0 < k) (hP : 0 < P) (hr : 0 < r) :
    ∀ᶠ n in atTop, P ^ n * Real.exp (-k * R n) ≤ r ^ n := by
  filter_upwards [hR.eventually (eventually_ge_atTop ((Real.log P - Real.log r) / k)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hnr : 0 < (n : ℝ) := by positivity
  have hl := (div_le_div_iff₀ hk hnr).mp h
  calc
    _ = Real.exp ((n : ℝ) * Real.log P + -k * R n) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]
    _ ≤ Real.exp ((n : ℝ) * Real.log r) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log hr]

noncomputable def rate (p : ℝ) : ℝ := (1-p)/p

theorem rate_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < rate p :=
  div_pos (sub_pos.mpr hp1) hp

/-- d and b need only range over the indicated one-sided intervals. -/
theorem squeeze {c l : ℝ} (hl : 0 ≤ l) (hc : l < c) (hc1 : c < 1)
    {w : ℕ → ℝ}
    (lo : ∀ d : ℝ, c < d → d < 1 → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n in atTop, D * rate d ^ n ≤ w n)
    (hi : ∀ b : ℝ, l < b → b < c → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n in atTop, w n ≤ C * rate b ^ n) :
    Tendsto (root w) atTop (𝓝 (rate c)) := by
  have hc0 := hl.trans_lt hc
  have hw : ∀ᶠ n in atTop, 0 ≤ w n := by
    obtain ⟨d, hd, hd1⟩ := exists_between hc1
    obtain ⟨D,hD,h⟩ := lo d hd hd1
    filter_upwards [h] with n hn
    exact (mul_nonneg hD.le (pow_nonneg (rate_pos (hc0.trans hd) hd1).le n)).trans hn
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
  · intro t ht
    have ht0 := (rate_pos hc0 hc1).trans ht
    have hsmall : 1 / (1+t) < c := by
      have := (div_lt_iff₀ hc0).mp ht
      exact (div_lt_iff₀ (by linarith : 0 < 1+t)).mpr (by linarith)
    obtain ⟨b, hb, hbc⟩ := exists_between (max_lt hc hsmall)
    have hbl := (le_max_left _ _).trans_lt hb
    have hb0 := hl.trans_lt hbl
    have hbt : rate b < t := by
      have := (div_lt_iff₀ (by linarith : 0 < 1+t)).mp ((le_max_right _ _).trans_lt hb)
      exact (div_lt_iff₀ hb0).mpr (by linarith)
    obtain ⟨C,hC,h⟩ := hi b hbl hbc
    filter_upwards [hw,h,(geomRoot hC (rate_pos hb0 (hbc.trans hc1))).eventually_lt_const hbt]
      with n hn hle htn
    exact lt_of_le_of_lt (Real.rpow_le_rpow hn hle (by positivity)) htn



/-- S453, from the two sums and positivity. The zeroth terms are irrelevant. -/
theorem S453 {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {a : ℕ → ℝ}
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (sub : ∀ b : ℝ, 0 < b → b < c → Summable (fun n => a n / rate b ^ n))
    (sup : ∀ d : ℝ, c < d → d < 1 → Summable (fun n => rate d ^ n / a n)) :
    Tendsto (root a) atTop (𝓝 ((1-c)/c)) := by
  apply squeeze le_rfl hc hc1
  · intro d hd hd1
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [ha,(sup d hd hd1).tendsto_atTop_zero.eventually_lt_const one_pos]
      with n hn hs
    rw [one_mul]
    exact (div_lt_one hn).mp hs |>.le
  · intro b hb hbc
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [(sub b hb hbc).tendsto_atTop_zero.eventually_lt_const one_pos] with n hs
    rw [one_mul]
    exact ((div_lt_one (pow_pos (rate_pos hb (hbc.trans hc1)) n)).mp hs).le

theorem penalty {R : ℕ → ℝ} (hR : Tendsto (fun n => R n / (n : ℝ)) atTop atTop)
    {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ∀ᶠ n in atTop,
      (8 : ℝ)^n * max 1 (r^n) * Real.exp (-k * R n) ≤ r ^ n := by
  have hP : 0 < 8 * max 1 r := by positivity
  filter_upwards [absorb hR hk hP hr] with n hn
  rw [mul_pow] at hn
  apply le_trans _ hn
  have hmax : max 1 (r^n) ≤ max 1 r ^ n := by
    apply max_le
    · exact one_le_pow₀ (le_max_left _ _)
    · exact pow_le_pow_left₀ hr.le (le_max_right _ _) _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmax (by positivity)) (Real.exp_pos _).le

/-- S454, with the two constants in the upper bound independent of n. -/
theorem S454 {c : ℝ} (hc : 1/4 < c) (hc1 : c < 1)
    {R : ℕ → ℝ} (hR : Tendsto (fun n => R n / (n : ℝ)) atTop atTop)
    {w : ℕ → ℝ}
    (lo : ∀ d : ℝ, c < d → d < 1 → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n in atTop, D * rate d ^ n ≤ w n)
    (hi : ∀ b : ℝ, 1/4 < b → b < c →
      ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧ ∀ᶠ n in atTop,
        w n ≤ A * rate b ^ n +
          8^n * max 1 (rate b ^ n) * C * Real.exp (-k * R n)) :
    Tendsto (root w) atTop (𝓝 ((1-c)/c)) := by
  apply squeeze (by norm_num : (0:ℝ) ≤ 1/4) hc hc1 lo
  intro b hb hbc
  obtain ⟨A,C,k,hA,hC,hk,h⟩ := hi b hb hbc
  have hr := rate_pos (by linarith : 0 < b) (hbc.trans hc1)
  refine ⟨A + C, add_pos hA hC, ?_⟩
  filter_upwards [h, penalty hR hk hr] with n hn hpen
  apply hn.trans
  rw [add_mul, mul_comm _ C, mul_assoc C]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpen hC.le)

#check S453
#check S454
#print axioms absorb
#print axioms squeeze
#print axioms S453
#print axioms penalty
#print axioms S454
end AntRoot
