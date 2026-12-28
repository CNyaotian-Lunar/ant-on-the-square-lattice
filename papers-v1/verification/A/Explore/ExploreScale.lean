import ExploreTail
namespace AntCycle
noncomputable section
open Filter
variable {a c C b ε : ℝ}

theorem power_error {m : ℕ} (hm : 0 < m) (ha : a < 1) (c ε : ℝ) :
    (c - ε / (m:ℝ)^(1-a/2) - c)^2 * (↑(2*m+1 : ℕ) : ℝ)^(2-a) ≤
    ε^2 * (3:ℝ)^(2-a) := by
  have h : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have he : (↑(2*m+1 : ℕ) : ℝ) ≤ 3 * (m:ℝ) := by push_cast; linarith
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) he
    (by linarith : 0 ≤ 2-a)) (sq_nonneg _)).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hp.le,
    show c - ε / (m:ℝ)^(1-a/2) - c = -(ε / (m:ℝ)^(1-a/2)) by ring,
    neg_sq,div_pow, pow_two ((m:ℝ)^(1-a/2)),← Real.rpow_add hp,
    show 1-a/2+(1-a/2) = 2-a by ring]
  have hh := Real.rpow_pos_of_pos hp (2-a)
  field_simp
  exact le_rfl

theorem cross_transfer {m : ℕ} {d : Bool} (hm : 0 < m)
    (ha : 0 ≤ a) (hu : a < 1) (hc : 0 < c) (hv : c < 1) (hC : 0 ≤ C)
    (he : 0 < ε) (he' : ε ≤ c)
    (hk : ε^2 * (C * (3:ℝ)^(2-a)) ≤ (1-a)*c*varBit c*(b/2))
    (hb : b ≤ crossProb c m d)
    (hs : ∀ z : Site m d, avg c (hit (sideArm z)) ≤ C * ((depth z).toNat + (1:ℝ)) ^ (-a)) :
    b/4 ≤ crossProb (c - ε / (m:ℝ)^(1-a/2)) m d := by
  let p := c - ε / (m:ℝ)^(1-a/2)
  have ht := Real.one_le_rpow (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (by linarith : 0 ≤ 1-a/2)
  have ht' : 0 < (m:ℝ)^(1-a/2) := by linarith
  have hp : 0 ≤ p := sub_nonneg.mpr ((div_le_self he.le ht).trans he')
  have hp' : p ≤ 1 := (sub_le_self c (div_nonneg he.le ht'.le)).trans hv.le
  have h := adaptive_transfer hp hp' hc.le hv.le (crossing_reveals m d)
  change varBit c * crossProb c m d ≤ varBit c * (2 * crossProb p m d) +
    (p-c)^2 * avg c (credit (@frontierMark m d) Finset.univ) at h
  have hq := mul_le_mul_of_nonneg_left (query_bound ha hu hc.le hv.le hC hs) (sq_nonneg (p-c))
  have hr := mul_le_mul_of_nonneg_left (power_error hm hu c ε) hC
  have hx : 0 < (1-a)*c := mul_pos (sub_pos.mpr hu) hc
  have hy : 0 < (1-a)*c*varBit c := mul_pos hx (mul_pos hc (sub_pos.mpr hv))
  change b/4 ≤ crossProb p m d
  apply le_of_mul_le_mul_left _ hy
  change C * ((p-c)^2 * (↑(2*m+1 : ℕ) : ℝ)^(2-a)) ≤ _ at hr
  linarith only [mul_le_mul_of_nonneg_left hb hy.le,mul_le_mul_of_nonneg_left h hx.le,hq,hr,hk]

theorem near_critical (ha : 0 ≤ a) (hu : a < 1) (hc : 0 < c) (hv : c < 1)
    (hC : 0 ≤ C) (hb : 0 < b)
    (hbox : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, b ≤ crossProb c m d)
    (harm : ∀ᶠ m : ℕ in atTop, ∀ d : Bool, ∀ z : Site m d,
      avg c (hit (sideArm z)) ≤ C * ((depth z).toNat + (1:ℝ)) ^ (-a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, ∀ d : Bool,
      b/4 ≤ crossProb (c - ε / (m:ℝ)^(1-a/2)) m d := by
  let K := (1-a)*c*varBit c*(b/2)
  let D := C * (3:ℝ)^(2-a)
  have hd : 0 ≤ D := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have hk : 0 < K := mul_pos (mul_pos (mul_pos (sub_pos.mpr hu) hc)
    (mul_pos hc (sub_pos.mpr hv))) (by linarith)
  let ε := min c (K / (D+1))
  have hd' : 0 < D+1 := by linarith
  have he : 0 < ε := lt_min hc (div_pos hk hd')
  have he' : ε ≤ c := min_le_left _ _
  have h0 : ε * (D+1) ≤ K := (le_div_iff₀ hd').mp (min_le_right _ _)
  have h1 : ε^2 * D ≤ K := by
    have h2 : ε^2 ≤ ε := by nlinarith [he'.trans hv.le]
    linarith [mul_le_mul_of_nonneg_right h2 hd]
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), hbox,harm] with m hm h1' h2' d
  exact cross_transfer hm ha hu hc hv hC he he' h1 (h1' d) (h2' d)
end
end AntCycle
#print axioms AntCycle.near_critical
