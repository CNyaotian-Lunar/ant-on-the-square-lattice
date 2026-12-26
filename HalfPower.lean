import ShellBoth
namespace Ant.Site
open Real
noncomputable section
theorem halfScale {N : ℕ} (h : 0 < N) {α : ℝ} (a : 0 < α) (u : α ≤ 1) :
    ∃ d : ℕ, 0 < d ∧ (N:ℝ)^(α/2) * d ≤ 2*N ∧ (N:ℝ)^(α/2) ≤ (d:ℝ)^α := by
  have n : (1:ℝ) ≤ N := by exact_mod_cast h
  let y := (N:ℝ)^((1:ℝ)/2)
  have m : 1 ≤ y := one_le_rpow n (by norm_num)
  have r : 0 ≤ (N:ℝ) := by positivity
  have e : y*y = N := by
    unfold y
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have l : y ≤ (⌈y⌉₊:ℝ) := Nat.le_ceil y
  have t : (⌈y⌉₊:ℝ) < y+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨⌈y⌉₊,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < ⌈y⌉₊ by linarith)
  · have w : (N:ℝ)^(α/2) ≤ y := Real.rpow_le_rpow_of_exponent_le n (by linarith)
    exact (mul_le_mul w (show (⌈y⌉₊:ℝ) ≤ 2*y by linarith) (by positivity) (by linarith)).trans
      (by nlinarith)
  · rw [show α/2 = 1/2*α by ring,Real.rpow_mul r]
    exact Real.rpow_le_rpow (by positivity) l a.le
#print axioms halfScale
end
end Ant.Site
