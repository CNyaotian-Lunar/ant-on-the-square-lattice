import Wired
namespace Ant.Site
open Real MeasureTheory Ant.BV
noncomputable section
def AnnGap (b : Bool) := ∃ c : ℝ, 0 < c ∧ c < 1 ∧
  ∀ x : Point, ∀ n : ℕ, 0 < n → prob critMark (wired b x n) ≤ c
theorem armMono (p : unitInterval) (b : Bool) (x : Point) {n d : ℕ} (a : n ≤ d) :
    prob p (spans b x d) ≤ prob p (spans b x n) := by
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u ⟨y,t,r⟩
  exact ⟨y,t,a.trans r⟩
theorem annPower {b : Bool} (a : AnnGap b) : CritArm b := by
  obtain ⟨c,h,l,w⟩ := a
  let α := -log c / log 5
  have e : 0 < α := div_pos (neg_pos.mpr (log_neg h l)) (log_pos (by norm_num))
  have v : (5:ℝ)^α*c = 1 := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<5),show log 5 * α = -log c from
      mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<5)).ne',exp_neg,exp_log h,inv_mul_cancel₀ h.ne']
  refine ⟨(2:ℝ)^α,α,by positivity,e,?_⟩
  intro x d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    by_cases sm : d ≤ 2
    · exact (mul_le_of_le_one_right (by positivity) (probLe _ _)).trans
        (rpow_le_rpow (by positivity) (by exact_mod_cast sm) e.le)
    let n := d/3
    have hn : 0 < n := by unfold n; omega
    have nd : n < d := by unfold n; omega
    have fd : d ≤ 5*n := by unfold n; omega
    have r := ih n nd hn
    have g := (armMono critMark b x (show 3*n ≤ d by unfold n; omega)).trans
      ((annulusBound critMark b x n hn).trans (mul_le_mul_of_nonneg_left (w x n hn) measureReal_nonneg))
    have t := rpow_le_rpow (show (0:ℝ) ≤ d by positivity)
      (show (d:ℝ) ≤ 5*n by exact_mod_cast fd) e.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at t
    apply (mul_le_mul t g measureReal_nonneg (by positivity)).trans
    rw [show (5:ℝ)^α * (n:ℝ)^α * (prob critMark (spans b x n)*c) =
      (5^α*c)*((n:ℝ)^α*prob critMark (spans b x n)) by ring,v,one_mul]
    exact r
theorem byAnnuli (a : AnnGap true) (b : AnnGap false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byTwoArms (annPower a) (annPower b)
#print axioms byAnnuli
end
end Ant.Site
