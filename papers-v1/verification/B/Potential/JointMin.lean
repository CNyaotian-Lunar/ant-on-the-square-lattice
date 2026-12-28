import FlowRat
open AntW AntFlow AntPair
namespace AntMin
theorem joint {N D R : ℕ} (hd : N ≤ D) (hr : N ≤ R) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ 1 ≤ a*b ∧
      sInf (potentials N D) = (a:ℝ) ∧ sInf (flows N R) = (b:ℝ) ∧
      (∃ x : Col N D → ℝ, AntExact.Low x ∧ (∀ i, ∃ q : ℚ, x i = q) ∧ layer N x = (a:ℝ)) ∧
      (∃ J : ArrayJ, Feasible N R J ∧ J false ∅ = 0 ∧
        (∀ d t, ∃ q : ℚ, J d t = q) ∧ cost N R J = (b:ℝ)) := by
  obtain ⟨x,a,hx,hq,ha,he⟩ := potential hd
  obtain ⟨J,b,⟨hj,hv⟩,hk,hb,hf⟩ := flow hr
  have hp := AntPot.product hd hr
  rw [he,hf] at hp
  have hu : 1 ≤ a*b := by exact_mod_cast hp
  have hn : 0 ≤ a := by
    apply (Rat.cast_nonneg (K:=ℝ)).mp
    rw [← ha,← sqVec,ss]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ b := by
    apply (Rat.cast_nonneg (K:=ℝ)).mp
    rw [← hb,← flowSq,ss]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨a,b,?_,?_,hu,he,hf,⟨x,hx,hq,ha⟩,J,hj,hv,hk,hb⟩
  · exact hn.lt_of_ne (by intro h; rw [← h,zero_mul] at hu; norm_num at hu)
  exact hm.lt_of_ne (by intro h; rw [← h,mul_zero] at hu; norm_num at hu)
#print axioms joint
end AntMin
