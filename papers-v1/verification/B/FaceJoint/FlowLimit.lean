import LowerFlow
import FiniteFlow
open Filter Topology AntW AntPair AntRoot AntAbe AntUpper AntMean
noncomputable section
namespace AntFlowRoot
variable {R : ℕ → ℕ} {c : ℝ}

def optimum (R : ℕ → ℕ) (n : ℕ) := sInf (flows n (R n))
def odds (d : ℝ) := d/(1-d)
def quarter (R : ℕ → ℕ) (n : ℕ) := R n / 4

def FaceTail (c : ℝ) := ∀ d : ℝ, c < d → d < 1 →
  ∃ A C k : ℝ, 0 < A ∧ 0 < C ∧ 0 < k ∧
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 0 < N → ∃ a b : AntMean.Field,
      Local a (M+3) ∧ a ∅ = 0 ∧ fixed b N ∧ TopMass b N (A * odds d ^ N) ∧
      Control (a-b) N (C * (max 1 (odds d))^N * Real.exp (-k*M))

lemma quarterGrowth (h : Growth R) : Growth (quarter R) := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [h.eventually (eventually_ge_atTop (4*t+4)),eventually_gt_atTop (0:ℕ)] with n hn hp
  have hh : (R n:ℝ) ≤ 4*(quarter R n:ℝ) + 3 := by
    exact_mod_cast (show R n ≤ 4*quarter R n + 3 by unfold quarter; omega)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have h2 := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp hn
  exact (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr (by linarith)

theorem upperBound (h : Growth R) (hc : 0 < c) (ht : FaceTail c)
    (d : ℝ) (hd : c < d) (hu : d < 1) : ∃ L : ℝ, 0 < L ∧
      ∀ᶠ n in atTop, optimum R n ≤ L * odds d ^ n := by
  obtain ⟨A,C,k,ha,hC,hk,hm⟩ := ht d hd hu
  have hr : 0 < odds d := div_pos (hc.trans hd) (sub_pos.mpr hu)
  have hq := quarterGrowth h
  have hpen := absorb (R:=fun n => (quarter R n:ℝ)) hq hk
    (by positivity : 0 < (2:ℝ)^51 * max 1 (odds d)) hr
  have htop : Tendsto (quarter R) atTop atTop := tendsto_atTop_mono' _ (large hq) tendsto_id
  refine ⟨16 * (C+A),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),large hq,htop.eventually hm,hpen]
    with n hn hl hh hp
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := hh n (by omega)
  have hd' : quarter R n + 3 + n + 1 ≤ R n := by unfold quarter at *; omega
  refine (finiteBound (by omega) h₁ h₂ hd' h₅ h₃ h₄).trans ?_
  rw [mul_assoc 16,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ?_ le_rfl
  rw [mul_pow] at hp
  calc
    _ = C * ((2^51:ℝ)^n * max 1 (odds d)^n * Real.exp (-k * quarter R n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC.le

theorem below (h : Growth R) (hc : 0 < c) (hu : c < 1) (ht : FaceTail c)
    (t : ℝ) (htc : odds c < t) : ∀ᶠ n in atTop, root (optimum R) n < t := by
  have ht0 := (div_pos hc (sub_pos.mpr hu)).trans htc
  have ht1 : 0 < 1+t := by linarith
  have hh : c < t/(1+t) := (lt_div_iff₀ ht1).mpr (by
    have := (div_lt_iff₀ (sub_pos.mpr hu)).mp htc
    linarith)
  obtain ⟨d,hd,hdl⟩ := exists_between hh
  have hd1 := hdl.trans ((div_lt_iff₀ ht1).mpr (by linarith : t < 1*(1+t)))
  have hdt : odds d < t := (div_lt_iff₀ (sub_pos.mpr hd1)).mpr (by
    have := (lt_div_iff₀ ht1).mp hdl
    linarith)
  obtain ⟨L,hL,hh⟩ := upperBound h hc ht d hd hd1
  have hp : 0 < odds d := div_pos (hc.trans hd) (sub_pos.mpr hd1)
  filter_upwards [large h,hh,(geomRoot hL hp).eventually_lt_const hdt] with n hn he htn
  obtain ⟨_,b,_,hb,_,_,hf,_⟩ := AntMin.joint le_rfl hn
  have hz : 0 ≤ optimum R n := by rw [optimum,hf]; exact_mod_cast hb.le
  exact lt_of_le_of_lt (Real.rpow_le_rpow hz he (by positivity)) htn

theorem limit (ha : Abe pc) (hv : VolumeTail pc) (hr : CriticalRSW)
    (ht : FaceTail pc) (h : Growth R) :
    Tendsto (root (optimum R)) atTop (𝓝 (pc/(1-pc))) := by
  refine tendsto_order.mpr ⟨?_,below h (by linarith [pc_bounds.1]) (strict pc_pos pc_bounds.2 hr) ht⟩
  intro t htc
  filter_upwards [large h,lower ha hv hr t htc] with n hn hl
  exact hl _ (AntConstruct.exists_iff.mpr hn)
#print axioms upperBound
#print axioms limit
end AntFlowRoot
