import ScaleSeed
namespace Ant.Site
open Real
noncomputable section
theorem toMissRate (a : unitInterval → ℕ → ℝ)
    (pos : ∀ p n, 0 ≤ a p n) (d : ∀ p, Doubles (a p))
    (u : ∀ p N, 0 < N → law.real (miss p N) ≤ (N:ℝ)*a p N)
    (decay : ∃ C B η : ℝ, 0 < C ∧ 0 < B ∧ 0 < η ∧ ∀ p : unitInterval,
      pc < p.val → p.val < 1 → ∀ n : ℕ, 0 < n →
      a p n ≤ C * exp (-(B * (p.val-pc) * (n:ℝ)^η))) : MissRate := by
  obtain ⟨C,B,η,c,b,e,h⟩ := decay
  obtain ⟨D,K,pd,seed⟩ := seedScale c b e
  refine ⟨1/D,K,by positivity,by positivity,?_⟩
  intro p l r M
  have pe := sub_pos.mpr l
  obtain ⟨n,pn,sz,z⟩ := seed _ pe (by linarith [pcSpec.1])
  have t := (mul_le_mul_of_nonneg_left (h p l r n pn)
    (by positivity : 0 ≤ 36*(n:ℝ)^2)).trans z
  obtain ⟨N,g,sm⟩ := dyadicRate _ (pos p) (d p) n pn t (M+1)
  refine ⟨N,by omega,(u p N (by omega)).trans (sm.trans ?_)⟩
  apply exp_le_exp.mpr
  apply neg_le_neg
  rw [rpow_natCast]
  have s := (le_div_iff₀ (by positivity : 0 < (p.val-pc)^K)).mp sz
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) N)]
#print axioms toMissRate
end
end Ant.Site
