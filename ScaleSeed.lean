import DoubleScale
namespace Ant.Site
open Real
noncomputable section
theorem seedScale {C B η : ℝ} (hc : 0 < C) (hb : 0 < B) (he : 0 < η) :
    ∃ D : ℝ, ∃ K : ℕ, 0 < D ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ D/ε^K ∧
        36*(n:ℝ)^2 * (C * exp (-(B * ε * (n:ℝ)^η))) ≤ exp (-1) := by
  obtain ⟨K,k⟩ := exists_nat_gt (3/η)
  have pk : 0 < (K:ℝ) := lt_trans (by positivity) k
  have e : 3 ≤ η * K := by linarith [(div_lt_iff₀ he).mp k]
  let A := 36*C*((K:ℝ)/B)^K / exp (-1)
  have pa : 0 < A := by unfold A; positivity
  refine ⟨A+1,K,by positivity,?_⟩
  intro ε pe le
  let n := ⌈A/ε^K⌉₊
  have low : A/ε^K ≤ n := Nat.le_ceil _
  have pn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) low
  have hn : 0 < n := by exact_mod_cast pn
  refine ⟨n,hn,?_,?_⟩
  · have t : (n:ℝ) < A/ε^K + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [add_div]
    exact t.le.trans (add_le_add le_rfl ((one_le_div (by positivity)).mpr (pow_le_one₀ pe.le le)))
  · have q := slowExp (N := K) (by exact_mod_cast pk) e (mul_pos hb pe)
      (R := n) (by exact_mod_cast Nat.succ_le_of_lt hn)
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q hc.le)
      (by positivity : 0 ≤ 36*(n:ℝ)^2)).trans
    unfold A at low
    rw [div_pow (K:ℝ) B] at low
    rw [div_pow,mul_pow]
    field_simp at low ⊢
    linarith
#print axioms seedScale
end
end Ant.Site
