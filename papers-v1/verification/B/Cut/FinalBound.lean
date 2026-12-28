import Grouped
open AntW AntFlow AntPair
noncomputable section
namespace AntCut
variable {N D M R S : ℕ}
lemma poly (N : ℕ) : (N:ℝ)+1 ≤ 2^N := by exact_mod_cast Nat.lt_two_pow_self (n:=N)
lemma mult (hn : 0 < N) : multiplicity N ≤ (2:ℝ)^(17*N) := by
  rw [multiplicity,show (16:ℝ)=2^4 by norm_num,← pow_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (poly N)
    (by positivity : (0:ℝ) ≤ 2^((N+1)*4))) (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma oneDelta (x : Col M D → ℝ) (i : Col N R) :
    delta N R x i ^ 2 ≤ (2:ℝ)^(8*N) * weight (cut N D x) i.val := by
  let a := cut N D x
  have hb := changeBound a ((col_spec _).mp i.property).2.2
  have he : |delta N R x i| ≤ (2:ℝ)^(4*N) * Real.sqrt (weight a i.val) := by
    rw [actualChange,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine hb.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (poly N)
      (by unfold stepBound; positivity : 0 ≤ stepBound a i.val)) (by positivity)) ?_
    unfold stepBound
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← pow_add,← pow_add,← pow_add]
    rw [show N+N+N+N=4*N by omega]
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (wpos a _),← pow_mul,show 4*N*2=8*N by omega] at h
  exact h

theorem repairBound (x : Col M D → ℝ) (hn : 0 < N) (R : ℕ) :
    normSq (delta N R x) ≤ ((2:ℝ)^25)^N * lowEnergy N x := by
  refine (Finset.sum_le_sum (fun i _ => oneDelta x i)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (weightSum (cut N D x) R) (by positivity)).trans ?_
  have hl : 0 ≤ lowEnergy N (cut N D x) := by
    rw [← lowSq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [lowerCut x le_rfl] at hl ⊢
  rw [← mul_assoc,← pow_mul]
  apply mul_le_mul_of_nonneg_right _ hl
  refine (mul_le_mul_of_nonneg_left (mult hn) (by positivity)).trans ?_
  rw [← pow_add,show 8*N+17*N=25*N by omega]

theorem exactBound (x : Col M D → ℝ) (hn : 0 < N) (hr : D+N ≤ R) :
    sInf (potentials N R) ≤ 16 * (mass x N + ((2:ℝ)^25)^N * lowEnergy N x) := by
  apply corrected x (delta N R x) hn (by omega)
  · rw [delta,add_sub_cancel]; exact low _ hr
  rw [lowerCut x (by omega : D ≤ R)]
  exact repairBound x hn R

theorem jointBound (x : Col M D → ℝ) (hn : 0 < N) (hr : D+N ≤ R) (hs : N ≤ S) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ 1 ≤ a*b ∧
      sInf (potentials N R) = (a:ℝ) ∧ sInf (flows N S) = (b:ℝ) ∧
      (a:ℝ) ≤ 16 * (mass x N + ((2:ℝ)^25)^N * lowEnergy N x) := by
  obtain ⟨a,b,ha,hb,hab,he,hf,_⟩ := AntMin.joint (show N ≤ R by omega) hs
  exact ⟨a,b,ha,hb,hab,he,hf,he ▸ exactBound x hn hr⟩
#print axioms repairBound
#print axioms exactBound
#print axioms jointBound
end AntCut
