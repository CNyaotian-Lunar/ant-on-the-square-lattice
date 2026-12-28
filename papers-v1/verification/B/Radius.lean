import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Filter Topology Real
namespace AntRadius

/-- S465 torus length, with the natural ceiling. -/
noncomputable def side (R m : ℝ) := 4*m*↑⌈(R+1)/m⌉₊

theorem logSide {R m : ℝ} (hR : 0 ≤ R) (hm : 1 ≤ m) :
    log (side R m) ≤ log m + 8 + R/m := by
  have hm0 : 0 < m := by linarith
  have hq : 0 < (R+1)/m := by positivity
  have hceil := Nat.ceil_lt_add_one hq.le
  have hpos := hq.trans_le (Nat.le_ceil _)
  have hu : side R m ≤ 8 * m * (1+R/m) := by
    unfold side
    have h := mul_le_mul_of_nonneg_left hceil.le (by positivity : 0 ≤ 4*m)
    apply h.trans
    field_simp
    nlinarith
  have hs : 0 < side R m := by unfold side; positivity
  apply (log_le_log hs hu).trans
  have hp : 0 < 1+R/m := by positivity
  rw [log_mul (by positivity) hp.ne', log_mul (by norm_num) hm0.ne']
  linarith [log_le_sub_one_of_pos hp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

/-- The uniform log inequality is the non-formalized probabilistic input.
A = 4 ε. H n = log (W n * u_c ^ n). -/
def Torus (H R : ℕ → ℝ) (a A C : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m : ℕ, M ≤ m → 1 ≤ m →
    A * n / (m : ℝ)^a - C * (1 + R n / m) - 2 * log (side (R n) m) ≤ H n

theorem reduce {H R : ℕ → ℝ} {a A C : ℝ} {M : ℕ}
    (hR : ∀ n, 0 ≤ R n) (h : Torus H R a A C M) :
    ∀ᶠ n in atTop, ∀ m : ℕ, M ≤ m → 1 ≤ m →
      A * n / (m : ℝ)^a ≤ H n + (C+16) * (1 + R n / m) + 2 * log m := by
  filter_upwards [h] with n hn
  intro m hm hm1
  have h0 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hf := div_nonneg (hR n) (Nat.cast_nonneg (α := ℝ) m)
  linarith [hn m hm hm1, logSide (hR n) h0]

theorem necessity {H R : ℕ → ℝ} {a A C : ℝ} {M : ℕ}
    (hR : ∀ n, 0 ≤ R n) (ha : a < 1) (hA : 0 < A) (hC : 0 ≤ C)
    (h : Torus H R a A C M) (ht : Tendsto (fun n => H n / n) atTop (𝓝 0)) :
    Tendsto (fun n => R n / n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let D := C+16
  have hD : 0 < D := by unfold D; linarith
  have hx := ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hA
  obtain ⟨m, hk, hm, hm1⟩ := ((hx.eventually (eventually_gt_atTop (D*K))).and
    ((eventually_ge_atTop M).and (eventually_ge_atTop 1))).exists
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
  have hgap : 0 < A / (m:ℝ)^a - D*K/m := by
    change D*K < A * (m:ℝ)^(1-a) at hk
    rw [rpow_sub hm0, rpow_one] at hk
    rw [sub_pos]
    field_simp at hk ⊢
    linarith
  have hz := ht.add ((tendsto_const_nhds (x := D+2*log m)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at hz
  filter_upwards [reduce hR h, hz.eventually_lt_const hgap, eventually_gt_atTop 0]
    with n hn he hn0
  have hn' : 0 < (n:ℝ) := by positivity
  by_contra! hl
  have hr := (div_lt_iff₀ hn').mp hl
  have hu := hn m hm hm1
  change A * n / (m:ℝ)^a ≤ H n + D * (1 + R n / m) + 2 * log m at hu
  have hb := mul_lt_mul_of_pos_left hr hD
  have hb2 := mul_lt_mul_of_pos_left hb (rpow_pos_of_pos hm0 a)
  field_simp at he hu
  linarith



theorem recovered {w R : ℕ → ℝ} {a A C u : ℝ} {M : ℕ}
    (hR : ∀ n, 0 ≤ R n) (ha : a < 1) (hA : 0 < A) (hC : 0 ≤ C)
    (hu : 0 < u) (hw : ∀ᶠ n in atTop, 0 < w n)
    (h : Torus (fun n => log (w n * u^n)) R a A C M)
    (ht : Tendsto (fun n => w n ^ (1 / (n : ℝ))) atTop (𝓝 (1/u))) :
    Tendsto (fun n => R n / n) atTop atTop := by
  apply necessity hR ha hA hC h
  have hz := (ht.mul (tendsto_const_nhds (x := u)))
  rw [one_div, inv_mul_cancel₀ hu.ne'] at hz
  have hz' := hz.log one_ne_zero
  rw [log_one] at hz'
  apply hz'.congr'
  filter_upwards [hw, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [log_mul (by positivity) hu.ne', log_rpow hn, log_mul hn.ne' (by positivity), log_pow]
  field_simp

theorem scale_limit : Tendsto (fun n : ℕ => (n:ℝ) / log n) atTop atTop := by
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have ht : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat
  have ht' : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨ht, ?_⟩
    filter_upwards [hnat.eventually (eventually_gt_atTop 1)] with n hn
    exact div_pos (log_pos hn) (by linarith)
  simpa only [Pi.inv_def, inv_div] using ht'.inv_tendsto_nhdsGT_zero

/-- Floor of x/K, with x=(n/log n)^(1/a), K≥1. -/
theorem scale_bounds {n K a : ℝ} (hn : 0 < n) (hl : 1 ≤ log n) (hK : 1 ≤ K)
    (ha : 0 < a) {m : ℝ} (hm : 0 < m) (hx : m ≤ (n/log n)^(1/a) / K) :
    K^a * log n ≤ n/m^a ∧ log m ≤ (1/a)*log n := by
  have hl0 : 0 < log n := by linarith
  have hK0 : 0 < K := by linarith
  have h := (le_div_iff₀ hK0).mp hx
  constructor
  · have ht := rpow_le_rpow (mul_pos hm hK0).le h ha.le
    rw [one_div, rpow_inv_rpow (by positivity) ha.ne', mul_rpow hm.le hK0.le] at ht
    apply (le_div_iff₀ (rpow_pos_of_pos hm a)).mpr
    linarith [(le_div_iff₀ hl0).mp ht]
  · have he : m ≤ n^(1/a) := (le_mul_of_one_le_right hm.le hK).trans
      (h.trans (rpow_le_rpow (by positivity) (div_le_self hn.le hl) (by positivity)))
    simpa only [log_rpow hn] using log_le_log hm he



/-- P1 strengthened necessary radius for a polynomial relative error. -/
theorem polynomial {w R : ℕ → ℝ} {a A C u B : ℝ} {M : ℕ}
    (hR : ∀ n, 0 ≤ R n) (ha : 0 < a) (hA : 0 < A) (hC : 0 ≤ C)
    (hu : 0 < u) (hw : ∀ᶠ n in atTop, 0 < w n)
    (h : Torus (fun n => log (w n * u^n)) R a A C M)
    (ht : ∀ᶠ n in atTop, w n * u^n ≤ (n:ℝ)^B) :
    ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/a) ≤ R n := by
  let D := C + 16
  have hD : 0 < D := by unfold D; linarith
  obtain ⟨K, hKbig, hK⟩ := ((((tendsto_rpow_atTop ha).const_mul_atTop hA).eventually
    (eventually_gt_atTop (B + 2*D + 2*(1/a)))).and (eventually_ge_atTop 1)).exists
  have hK0 : 0 < K := by linarith
  have hx := ((tendsto_rpow_atTop (by positivity : 0 < 1/a)).comp
    scale_limit).atTop_mul_const (inv_pos.mpr hK0)
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨1/(2*K), by positivity, ?_⟩
  filter_upwards [reduce hR h, ht, hw, hx.eventually (eventually_ge_atTop ((M:ℝ)+2)),
    (tendsto_log_atTop.comp hnat).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with n hn hp hw' hlarge hl hn0
  have hn' : 0 < (n:ℝ) := by positivity
  change 1 ≤ log (n:ℝ) at hl
  have hl0 : 0 < log n := by linarith
  let x := ((n:ℝ)/log n)^(1/a)
  change (M:ℝ)+2 ≤ x * K⁻¹ at hlarge
  rw [← div_eq_mul_inv] at hlarge
  let m := ⌊x / K⌋₊
  have hf : x/K < (m:ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : M ≤ m := by exact_mod_cast (by linarith : (M:ℝ) ≤ m)
  have hm1 : 1 ≤ m := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α := ℝ) M] : (1:ℝ) ≤ m)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
  have hmle : (m:ℝ) ≤ x/K := Nat.floor_le (by unfold x; positivity)
  obtain ⟨hlow,hlog⟩ := scale_bounds hn' hl hK ha hm0 hmle
  have hupper := log_le_log (mul_pos hw' (pow_pos hu n)) hp
  rw [log_rpow hn'] at hupper
  have hcut := hn m hm hm1
  change A * n / (m:ℝ)^a ≤ log (w n * u^n) + D * (1 + R n / m) + 2 * log m at hcut
  have hrad : log n ≤ R n / m := by
    by_contra! hlt
    have h1 := mul_lt_mul_of_pos_right hKbig hl0
    have h2 := mul_le_mul_of_nonneg_left hlow hA.le
    have h3 := mul_lt_mul_of_pos_left (by linarith : 1 + R n / m < 2 * log n) hD
    rw [← mul_div_assoc] at h2
    linarith
  have hfrac : 1/(2*K) * x ≤ (m:ℝ) := by
    have hhalf : x/K ≤ 2*(m:ℝ) := by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm1]
    field_simp at hhalf ⊢
    linarith
  change 1/(2*K) * log n * x ≤ R n
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hfrac hl0.le).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hm0).mp hrad)

#print side
#print Torus
#check recovered
#check polynomial
#print axioms logSide
#print axioms necessity
#print axioms recovered
#print axioms polynomial
end AntRadius

