import Root
import Radius
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Real Topology AntRoot AntRadius
namespace AntP1

noncomputable def odds (p : ℝ) := p / (1-p)
noncomputable def cost (q : ℕ → ℝ) (n : ℕ) :=
  q n + 8^n * ∑ j ∈ Finset.range n, q j
noncomputable def energy (q : ℕ → ℝ) (n : ℕ) (p : ℝ) :=
  odds p ^ n * q n + ∑ j ∈ Finset.range n, odds p ^ j * q j

theorem odds_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : 0 < odds p :=
  div_pos hp (sub_pos.mpr hp1)

theorem logOdds {p c : ℝ} (hp : 0 < p) (hpc : p < c) (hc : c < 1) :
    4*(c-p) ≤ log (odds c) - log (odds p) := by
  let f := fun x : ℝ => log x - log (1-x)
  let g := fun x : ℝ => 1/x - (-1)/(1-x)
  have he (x : ℝ) (hx : x ∈ Set.Icc p c) : HasDerivAt f (g x) x := by
    have h₁ := hp.trans_le hx.1
    have h₂ := sub_pos.mpr (hx.2.trans_lt hc)
    exact ((hasDerivAt_id' x).log h₁.ne').sub
      (((hasDerivAt_id' x).const_sub 1).log h₂.ne')
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f g hpc
    (fun x hx => (he x hx).continuousAt.continuousWithinAt)
    (fun x hx => he x (Set.Ioo_subset_Icc_self hx))
  have h₁ := hp.trans hx.1
  have h₂ := sub_pos.mpr (hx.2.trans hc)
  have h₃ : 4 ≤ g x := by
    unfold g
    field_simp
    nlinarith [sq_nonneg (2*x-1)]
  unfold odds
  rw [log_div (hp.trans hpc).ne' (sub_pos.mpr hc).ne',
      log_div hp.ne' (sub_pos.mpr (hpc.trans hc)).ne']
  exact (le_div_iff₀ (sub_pos.mpr hpc)).mp (h₃.trans_eq h)

theorem compare {p : ℝ} {n : ℕ} {q : ℕ → ℝ}
    (hp : 1/9 ≤ p) (hp1 : p < 1) (hq : ∀ j, 0 ≤ q j) :
    energy q n p ≤ odds p ^ n * cost q n := by
  have ho := odds_pos (by linarith : 0 < p) hp1
  have h8 : 1 ≤ odds p * 8 := by
    unfold odds
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sub_pos.mpr hp1)).mpr (by linarith)
  unfold energy cost
  rw [mul_add, ← mul_assoc, Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (hq j)
  have hle := (Finset.mem_range.mp hj).le
  calc
    odds p ^ j ≤ odds p ^ j * 8 ^ j := le_mul_of_one_le_right
      (pow_nonneg ho.le _) (one_le_pow₀ (by norm_num))
    _ = (odds p * 8) ^ j := (mul_pow _ _ _).symm
    _ ≤ (odds p * 8) ^ n := pow_le_pow_right₀ h8 hle
    _ = _ := mul_pow _ _ _

theorem sideBounds {R m : ℝ} (hr : 0 ≤ R) (hm : 1 ≤ m) :
    0 < side R m ∧ 2*side R m/m ≤ 16*(1+R/m) := by
  have hm0 : 0 < m := by linarith
  have hq : 0 < (R+1)/m := by positivity
  have hpos := hq.trans_le (Nat.le_ceil _)
  unfold side
  constructor
  · positivity
  · have hceil := Nat.ceil_lt_add_one hq.le
    field_simp at hceil ⊢
    linarith



theorem fromEnergy {R c b p a ε : ℝ} {n m : ℕ} {q : ℕ → ℝ}
    (hr : 0 ≤ R) (hm : 1 ≤ m) (hc : c < 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hp : 1/9 ≤ p) (hpc : p < c) (he : c-p = ε / (m:ℝ)^a)
    (hq : ∀ j, 0 ≤ q j) (hw : 0 < cost q n)
    (hen : b^(2*side R m / (m:ℝ)) ≤ side R m ^ 2 * p^2 * energy q n p) :
    4*ε*n/(m:ℝ)^a - (-16*log b)*(1+R/m) - 2*log (side R m)
      ≤ log (cost q n * odds c ^ n) := by
  have hp0 : 0 < p := by linarith
  have hp1 := hpc.trans hc
  have ho := odds_pos hp0 hp1
  have hco := odds_pos (hp0.trans hpc) hc
  obtain ⟨hs,hside⟩ := sideBounds hr (show 1 ≤ (m:ℝ) by exact_mod_cast hm)
  have hbase := rpow_pos_of_pos hb (2*side R m/(m:ℝ))
  have hene := hen.trans (mul_le_mul_of_nonneg_left
    (compare (n := n) hp hp1 hq) (by positivity))
  have hlog := log_le_log hbase hene
  rw [log_rpow hb, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) hw.ne', log_pow] at hlog
  rw [log_mul hw.ne' (by positivity), log_pow]
  have h1 := mul_le_mul_of_nonpos_right hside (log_nonpos hb.le hb1)
  have h2 := mul_le_mul_of_nonneg_left (logOdds hp0 hpc hc) (Nat.cast_nonneg n)
  rw [he] at h2
  norm_num at hlog
  have h3 : 4*ε*n/(m:ℝ)^a = (n:ℝ)*(4*(ε/(m:ℝ)^a)) := by ring
  rw [h3]
  linarith [log_nonpos hp0.le hp1.le]

/-- At each degree, q is the row of nonnegative squared layer norms of a minimizer. -/
def Super (Q : ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ d : ℝ, c < d → d < 1 → ∃ D : ℝ, 0 < D ∧
    ∀ᶠ n in atTop, D ≤ energy (Q n) n d

def Sub (w R : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ b : ℝ, 1/4 < b → b < c → ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧
    ∀ᶠ n in atTop, w n ≤ A * rate b ^ n +
      8^n * max 1 (rate b ^ n) * C * exp (-k * R n)

def Winding (Q : ℕ → ℕ → ℝ) (R : ℕ → ℝ) (c a ε b : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ m : ℕ, M ≤ m → 1 ≤ m →
    let p := c - ε / (m:ℝ)^a
    b^(2*side (R n) m / (m:ℝ)) ≤ side (R n) m ^ 2 * p ^ 2 * energy (Q n) n p

theorem lower {Q : ℕ → ℕ → ℝ} {c : ℝ} (hc : 1/4 < c)
    (hQ : ∀ n j, 0 ≤ Q n j) (h : Super Q c) :
    ∀ d : ℝ, c < d → d < 1 → ∃ D : ℝ, 0 < D ∧
      ∀ᶠ n in atTop, D * rate d ^ n ≤ cost (Q n) n := by
  intro d hd hd1
  have hd0 : 0 < d := by linarith
  obtain ⟨D,hD,hlo⟩ := h d hd hd1
  refine ⟨D,hD,?_⟩
  filter_upwards [hlo] with n hn
  have hh := hn.trans (compare (by linarith : 1/9 ≤ d) hd1 (hQ n))
  have eq : rate d = (odds d)⁻¹ := by simp [rate,odds]
  rw [eq, inv_pow, ← div_eq_mul_inv]
  exact (div_le_iff₀ (pow_pos (odds_pos hd0 hd1) n)).mpr (by rwa [mul_comm])



noncomputable def value (Q : ℕ → ℕ → ℝ) (n : ℕ) := cost (Q n) n

theorem joint {Q : ℕ → ℕ → ℝ} {R : ℕ → ℝ} {c a ε b : ℝ} {M : ℕ}
    (hc : 1/4 < c) (hc1 : c < 1) (ha : 0 < a) (ha1 : a < 1)
    (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hR : ∀ n, 0 ≤ R n) (hQ : ∀ n j, 0 ≤ Q n j)
    (hsup : Super Q c) (hsub : Sub (value Q) R c) (hwind : Winding Q R c a ε b M) :
    (Tendsto (fun n => value Q n ^ (1 / (n : ℝ))) atTop (𝓝 ((1-c)/c)) ↔
      Tendsto (fun n => R n / n) atTop atTop) ∧
    (∀ B : ℝ, (∀ᶠ n in atTop, value Q n * odds c ^ n ≤ (n:ℝ)^B) →
      ∃ k : ℝ, 0 < k ∧ ∀ᶠ (n : ℕ) in atTop, k * log n * ((n:ℝ)/log n)^(1/a) ≤ R n) := by
  have hc0 : 0 < c := by linarith
  have hco := odds_pos hc0 hc1
  have hlo := lower hc hQ hsup
  have hw : ∀ᶠ n in atTop, 0 < value Q n := by
    obtain ⟨d,hd,hd1⟩ := exists_between hc1
    obtain ⟨D,hD,he⟩ := hlo d hd hd1
    filter_upwards [he] with n hn
    exact (mul_pos hD (pow_pos (rate_pos (hc0.trans hd) hd1) n)).trans_le hn
  have hp := (tendsto_const_nhds (x := ε)).div_atTop
    ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨M', hM⟩ := eventually_atTop.1 (hp.eventually_lt_const
    (by linarith : (0:ℝ) < c-1/9))
  have ht : Torus (fun n => log (value Q n * odds c ^ n)) R a (4*ε)
      (-16*log b) (max M M') := by
    filter_upwards [hw,hwind] with n hn he
    intro m hm hm1
    have hsm : ε / (m:ℝ)^a < c-1/9 := hM m ((le_max_right _ _).trans hm)
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
    have hp0 : 0 < ε / (m:ℝ)^a := by positivity
    exact fromEnergy (hR n) hm1 hc1 hb hb1
      (by linarith : 1/9 ≤ c - ε / (m:ℝ)^a) (by linarith) (by ring)
      (hQ n) hn (he m ((le_max_left _ _).trans hm) hm1)
  have hA : 0 < 4*ε := by positivity
  have hC : 0 ≤ -16*log b := by linarith [log_nonpos hb.le hb1]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h
    apply recovered hR ha1 hA hC hco hw ht
    simpa only [odds, one_div, inv_div] using h
  · intro h
    exact AntRoot.S454 hc hc1 h hlo hsub
  · intro B h
    exact polynomial hR ha hA hC hco hw ht h

#print cost
#print energy
#print value
#print odds
#print Super
#print Sub
#print Winding
#check joint
#print axioms logOdds
#print axioms compare
#print axioms fromEnergy
#print axioms joint
end AntP1
