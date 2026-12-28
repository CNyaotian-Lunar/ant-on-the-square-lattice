import TransportBound
open Real AntW AntPair Axis Finset AntAbe AntTrial
noncomputable section
namespace OpenStep
variable {N R : ℕ}
def L := log (Site.odds pc)
def sigmoid (t : ℝ) := exp t / (1+exp t)
def p (N i : ℕ) := sigmoid (L - i/(N:ℝ))
def threshold (R : ℕ) := 1 / ((2:ℝ)*R+1)^8

lemma sig_mem (t : ℝ) : 0 < sigmoid t ∧ sigmoid t < 1 :=
  ⟨div_pos (exp_pos _) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma logit (t : ℝ) : log (Site.odds (sigmoid t)) = t := by
  have h : Site.odds (sigmoid t) = exp t := by
    unfold Site.odds sigmoid
    have h0 : 0 < 1 + exp t := by positivity
    have h1 := sub_pos.mpr (sig_mem t).2
    unfold sigmoid at h1
    rw [div_eq_iff h1.ne']
    field_simp
    ring
  rw [h,log_exp]

lemma p_zero (N : ℕ) (hu : pc < 1) : p N 0 = pc := by
  have h0 : 0 < Site.odds pc := div_pos Press.pc_strict_pos (sub_pos.mpr hu)
  simp only [p,Nat.cast_zero,zero_div,sub_zero,sigmoid,L,exp_log h0]
  rw [div_eq_iff (show 1+Site.odds pc ≠ 0 by positivity)]
  unfold Site.odds
  have hn := (sub_pos.mpr hu).ne'
  field_simp
  ring

lemma p_gap (N i : ℕ) : log (Site.odds (p N i)) - log (Site.odds (p N (i+1))) = 1/(N:ℝ) := by
  unfold p
  rw [logit,logit]
  push_cast
  ring

lemma p_step (hn : 1 ≤ N) (i : ℕ) :
    0 < p N (i+1) ∧ p N (i+1) < p N i ∧ p N i < 1 := by
  refine ⟨(sig_mem _).1,?_,(sig_mem _).2⟩
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  unfold p sigmoid
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : exp (L - ((i+1:ℕ):ℝ)/N) < exp (L - (i:ℝ)/N) := by
    rw [exp_lt_exp]
    exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right hn0).mpr (by simp)) _
  linarith

lemma reaches (hn : 1 ≤ N) (R : ℕ) :
    ∃ i, p N i ≤ threshold R := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have ht : 0 < threshold R := by unfold threshold;positivity
  obtain ⟨i,hi⟩ := exists_nat_gt ((L - log (threshold R)) * N)
  refine ⟨i,?_⟩
  have h : exp (L - (i:ℝ)/N) ≤ threshold R := by
    rw [← log_le_log_iff (exp_pos _) ht,log_exp]
    linarith [(lt_div_iff₀ hn0).mpr hi]
  exact (div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)).trans h

open Classical in
def stop (hn : 1 ≤ N) (R : ℕ) := Nat.find (reaches hn R)

theorem first (hn : 1 ≤ N) (R : ℕ) :
    p N (stop hn R) ≤ threshold R ∧ ∀ i < stop hn R, threshold R < p N i := by
  classical
  exact ⟨Nat.find_spec (reaches hn R),fun _ hi => lt_of_not_ge (Nat.find_min (reaches hn R) hi)⟩

lemma count (hn : 1 ≤ N) (hr : N ≤ R) :
    (stop hn R:ℝ)+2 ≤ (|L|+19)*((R:ℝ)+1)^3 := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
  have hR : 0 ≤ (R:ℝ) := by positivity
  have ht : 0 < threshold R := by unfold threshold;positivity
  have hs : (stop hn R:ℝ) ≤ (|L|+16*R)*N+1 := by
    cases he : stop hn R with
    | zero => simp;positivity
    | succ i =>
      have hi := (first hn R).2 i (by omega)
      have h : threshold R < exp (L - (i:ℝ)/N) :=
        hi.trans_le (div_le_self (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le))
      rw [← log_lt_log_iff ht (exp_pos _),log_exp,threshold,one_div,log_inv,log_pow] at h
      push_cast at h ⊢
      have hl := log_le_sub_one_of_pos (show 0 < 2*(R:ℝ)+1 by positivity)
      have hi' : (i:ℝ)/N ≤ |L|+16*R := by linarith [le_abs_self L]
      linarith [(div_le_iff₀ hn0).mp hi']
  have hnr : (N:ℝ) ≤ R := by exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_left hnr (show 0 ≤ |L|+16*R by positivity)
  have hcube : (R:ℝ)+1 ≤ ((R:ℝ)+1)^3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ (R:ℝ)+1 by linarith) (show 1 ≤ 3 by decide)
  nlinarith [mul_le_mul_of_nonneg_left hcube (abs_nonneg L),
    show 0 ≤ (R:ℝ)^3 by positivity]

#print axioms p_zero
#print axioms p_gap
#print axioms p_step
#print axioms first
#print axioms count
end OpenStep
namespace OpenStep
variable {N R : ℕ} {B : ℝ}

def iterate (N : ℕ) (X : (Data R → Bool) → ℝ) : ℕ → (Data R → Bool) → ℝ
  | 0 => X
  | i+1 => next (p N (i+1)) (p N i) X (iterate N X i)

def terminal (hn : 1 ≤ N) (X : (Data R → Bool) → ℝ) (d : Col N R → ℝ) :=
  finish N (p N (stop hn R)) (iterate N X (stop hn R)) d

theorem scheduled (hn : 1 ≤ N) (hr : N ≤ R) (hu : pc < 1)
    (X : (Data R → Bool) → ℝ) (d : Col N R → ℝ)
    (hx : ∀ x, |X x| ≤ R)
    (hl : AntExact.Low (terminal hn X d))
    (hB : 256*exp 1 ≤ B)
    (ht : AntCut.mass d N ≤ B*((R:ℝ)+1)^6 * Press.scale N R) :
    log (sInf (potentials N R)) ≤ N * Press.P ((R:ℝ)/N) + 12*log ((R:ℝ)+1) +
      log (8*(|L|+19)^2*B) :=
  upper hn hr (stop hn R) (p N) X (iterate N X) d (p_zero N hu) hu rfl
    (fun i _ => p_step hn i) (fun i _ => p_gap N i)
    (fun _ _ => rfl) hx hl hB ht (by positivity) (count hn hr)

#print axioms scheduled
end OpenStep
