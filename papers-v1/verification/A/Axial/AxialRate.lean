import AxialBlock
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open AntCycle AntTrial AntAbe AntBK MeasureTheory Filter Classical Finset Real
noncomputable section
namespace Axis
def pt (n : ℕ) : Plane := (n,0)
@[simp] theorem span_pt (n : ℕ) : spanBox (pt n) = n := by simp [pt,spanBox]
variable (q : Param) (m n : ℕ)
def tau := T q 0 (pt n)
theorem tau_mul : tau q m * tau q n ≤ tau q (m+n) := by
  have g := T_map q 0 (pt n) (fun i => pt m+i) (fun _ _ h => add_left_cancel h)
    (by simp only [Near,Prod.fst_add,Prod.snd_add]; intros; omega)
  dsimp only at g
  rw [add_zero,show pt m + pt n = pt (m+n) by simp [pt,Prod.mk_add_mk]] at g
  exact (mul_le_mul_of_nonneg_left g (show 0 ≤ tau q m from measureReal_nonneg)).trans
    (T_join q 0 (pt m) (pt (m+n)))
theorem tau_lb : q.p ^ (n+1) ≤ tau q n := by
  let S := (range (n+1)).image pt
  have hc : S.card = n+1 := by
    rw [show S = _ from rfl,card_image_of_injective _ (show Function.Injective pt by
      intro x y h; simpa [pt] using h),card_range]
  have e := prob_bits q.hp.le q.hu.le S true
  rw [hc] at e
  change (Q q.hp.le q.hu.le).real _ = q.p ^ (n+1) at e
  rw [← e]
  refine measureReal_mono ?_
  intro w hw
  have h (i : ℕ) (hi : i ≤ n) : w (pt i) = true :=
    hw _ (mem_image_of_mem _ (mem_range.mpr (by omega)))
  suffices g : ∀ j ≤ n, Conn (fun i => w i = true) (pt j) 0 from (g n le_rfl).rev
  intro j
  induction j with
  | zero => intro _; exact .stay (h 0 (by omega))
  | succ i ih =>
    intro hi
    exact Conn.step (y:=pt i) (h _ hi) (by right; refine ⟨rfl,?_,?_⟩ <;> simp [pt]; omega) (ih (by omega))
theorem tau_pos : 0 < tau q n := (pow_pos q.hp _).trans_le (tau_lb q n)
theorem tau_one : tau q n ≤ 1 := by
  unfold tau T
  apply (measureReal_mono (Set.subset_univ _)).trans
  simp
theorem powers (hm : 0 < m) : tau q n ^ m ≤ tau q (m*n) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · simp [h]
    rw [pow_succ,Nat.succ_mul]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (tau_pos q n).le).trans (tau_mul q _ _)
def rate := -log (tau q n) / (n:ℝ)
def zeta := sInf (Set.range (fun j => rate q (j+1)))
theorem rate_nn : 0 ≤ rate q n := div_nonneg
  (neg_nonneg.mpr (Real.log_nonpos (tau_pos q n).le (tau_one q n))) (by positivity)
theorem zeta_nn : 0 ≤ zeta q := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  exact rate_nn _ _
theorem zeta_le (hn : 0 < n) : zeta q ≤ rate q n := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact rate_nn _ _
  · exact ⟨n-1,by simp [Nat.sub_add_cancel hn]⟩
theorem tau_exp (hn : 0 < n) : tau q n ≤ exp (-(n:ℝ)*zeta q) := by
  rw [← Real.log_le_iff_le_exp (tau_pos q n)]
  linarith [(le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp (zeta_le q n hn)]
theorem lower (hm : 0 < m) : exp (-(m:ℝ)*zeta q) ≤ cost q m := by
  have hb (j : ℕ) : tau q j ^ m ≤ cost q m ^ j := by
    apply (powers q m j hm).trans
    apply blockT q _ _ hm
    simp [Nat.mul_comm]
  have hc : 0 < cost q m := (pow_pos (tau_pos q 1) m).trans_le (by simpa using hb 1)
  rw [← Real.le_log_iff_exp_le hc]
  suffices -log (cost q m) / (m:ℝ) ≤ zeta q by
    linarith [(div_le_iff₀ (by positivity : 0 < (m:ℝ))).mp this]
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  have e := Real.log_le_log (pow_pos (tau_pos q (j+1)) m) (hb (j+1))
  rw [Real.log_pow,Real.log_pow] at e
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
end Axis
#print axioms Axis.lower



