import WindowProb
namespace Ant.Site
noncomputable section
theorem nearSquare (b : Bool) (k : ℕ) (hk : 0 < k) : UniformCross b k (k+1) := by
  refine ⟨seedVal/4 / (((6*k+1:ℕ):ℝ)*2),div_pos (div_pos seedPos (by norm_num)) (by positivity),?_⟩
  intro n hn
  rw [div_le_iff₀ (by positivity),Nat.add_mul,one_mul]
  have w := windowBound critMark b (k*n) n (6*k) hn
  rw [Nat.mul_assoc 6 k n] at w
  exact ((easyLower b (k*n) (by positivity)).trans w).trans_eq (by ring)
#print axioms nearSquare
end
end Ant.Site
