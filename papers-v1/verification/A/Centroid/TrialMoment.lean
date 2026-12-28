import TrialLaw
open Real AntCycle Finset
noncomputable section
namespace AntTrial
variable {p C k : ℝ}

theorem geometric (hc : 0 < C) (hk : 0 < k) (R : ℕ) :
    ((R:ℝ)+1)^2 * (C * exp (-k*R)) ≤
      ((4/k)^2 * C * exp (k/2)) * exp (-k/2)^R := by
  let t := k * (R+1) / 4
  have h : (R:ℝ)+1 ≤ 4/k * exp t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    have h' := add_one_le_exp t
    unfold t at *
    linarith
  calc
    _ ≤ (4/k * exp t)^2 * (C * exp (-k*R)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by
      rw [mul_pow,← exp_nat_mul,← exp_nat_mul]
      push_cast
      calc
        _ = (4/k)^2 * C * (exp (2*t) * exp (-k*R)) := by ring
        _ = (4/k)^2 * C * (exp (k/2) * exp (R * (-k/2))) := by
          rw [← exp_add,← exp_add]
          unfold t
          ring_nf
        _ = _ := by ring

theorem uniform (hp : 0 ≤ p) (hu : p ≤ 1) (hc : 0 < C) (hk : 0 < k)
    (ht : Tail p C k) : ∃ B : ℝ, 0 < B ∧ ∀ R, moment p R ≤ B := by
  let q := exp (-k/2)
  let A := (4/k)^2 * C * exp (k/2)
  let B := A/(1-q)
  have hq : 0 < q := exp_pos _
  have hq' : 0 < 1-q := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hb : 0 < B := div_pos (by unfold A; positivity) hq'
  have e : B*(1-q)=A := div_mul_cancel₀ _ hq'.ne'
  have h (R : ℕ) : moment p R + B*q^R ≤ B := by
    induction R with
    | zero =>
      have hz (x : Data 0 → Bool) : trial 0 x = 0 := by
        exact abs_nonpos_iff.mp (by simpa using bound (R:=0) (world 0 x))
      simp [moment,avg,hz]
    | succ R ih =>
      have ha : ((R:ℝ)+1)^2 * avg p (hit (bad R)) ≤ A*q^R :=
        (mul_le_mul_of_nonneg_left (ht R) (sq_nonneg _)).trans (geometric hc hk R)
      rw [pow_succ]
      linarith only [ih,step hp hu R,ha,congrArg (fun v => v*q^R) e]
  exact ⟨B,hb,fun R => (le_add_of_nonneg_right (by positivity)).trans (h R)⟩
end AntTrial
#print axioms AntTrial.uniform
