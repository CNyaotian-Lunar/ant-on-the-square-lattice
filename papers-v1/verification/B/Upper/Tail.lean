import Moment
open AntW AntCut AntRoot AntPair Filter Topology
noncomputable section
namespace AntUpper
variable {R : ℕ → ℕ} {c : ℝ}
def Growth (R : ℕ → ℕ) := Tendsto (fun n => (R n:ℝ)/n) atTop atTop
lemma deep (h : Growth R) : Growth (depth R) := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [h.eventually (eventually_ge_atTop (t+3)),eventually_gt_atTop (0:ℕ)] with n hn hp
  have hh : (R n:ℝ) ≤ (depth R n:ℝ) + n + 2 := by
    exact_mod_cast (show R n ≤ depth R n + n + 2 by unfold depth; omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h2 := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith)
lemma large (h : Growth R) : ∀ᶠ n in atTop, n ≤ R n := by
  filter_upwards [h.eventually (eventually_ge_atTop 1),eventually_gt_atTop (0:ℕ)] with n hn hp
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  rw [one_mul] at he
  exact_mod_cast he
lemma deepTop (h : Growth R) : Tendsto (depth R) atTop atTop :=
  tendsto_atTop_mono' _ (large (deep h)) tendsto_id

theorem upper (h : Growth R) (hc1 : c < 1) (ht : Centroid c)
    (b : ℝ) (hb : 1/4 < b) (hbc : b < c) : ∃ L : ℝ, 0 < L ∧
      ∀ᶠ n in atTop, value R n ≤ L * rate b ^ n := by
  obtain ⟨A,C,k,ha,hc,hk,hm⟩ := ht b hb hbc
  have hr := rate_pos (by linarith : 0 < b) (hbc.trans hc1)
  have hpen := absorb (R:=fun n => (depth R n:ℝ)) (deep h) hk
    (by positivity : 0 < (2:ℝ)^25 * max 1 (rate b)) hr
  refine ⟨16 * (A+C),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),large h,(deepTop h).eventually hm,hpen]
    with n hn hl hh hp
  obtain ⟨M,x,hx,hy⟩ := hh
  have hd : depth R n + n ≤ R n := by unfold depth; omega
  refine (exactBound x hn hd).trans ?_
  rw [mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (massBound x hr ha hx n) ?_
  refine le_trans (mul_le_mul_of_nonneg_left ((lowBound x hr n).trans
    (mul_le_mul_of_nonneg_left hy (by positivity))) (by positivity)) ?_
  rw [mul_pow] at hp
  calc
    _ = C * ((2^25:ℝ)^n * max 1 (rate b)^n * Real.exp (-k * depth R n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le

lemma nonnegative (h : Growth R) : ∀ᶠ n in atTop, 0 ≤ value R n := by
  filter_upwards [large h] with n hn
  obtain ⟨a,b,ha,_,_,he,_⟩ := AntMin.joint hn le_rfl
  rw [value,he]
  exact_mod_cast ha.le
#print axioms upper
end AntUpper
