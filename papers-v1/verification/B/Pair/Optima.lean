import Pair
import Mathlib.Data.Real.Archimedean
open AntW AntFlow AntExact
namespace AntPair
variable {N D R : ℕ}
def potentials (N D : ℕ) : Set ℝ :=
  {a | ∃ x : Col N D → ℝ, Low x ∧ layer N x = a}
def flows (N R : ℕ) : Set ℝ :=
  {b | ∃ J : ArrayJ, Feasible N R J ∧ J false ∅ = 0 ∧ cost N R J = b}

theorem optima (ha : (potentials N D).Nonempty) (hb : (flows N R).Nonempty) :
    1 ≤ sInf (potentials N D) * sInf (flows N R) := by
  have hf : ∀ b ∈ flows N R, 1 ≤ sInf (potentials N D) * b := by
    rintro b ⟨J,h,_,rfl⟩
    have hp : 0 < cost N R J := by
      obtain ⟨_,x,hx,rfl⟩ := ha
      have hc : 0 ≤ cost N R J := by
        unfold cost
        apply add_nonneg <;> apply Finset.sum_nonneg <;> intros <;> positivity
      exact lt_of_le_of_ne hc (by intro he; have := product h hx; rw [← he,mul_zero] at this; linarith)
    apply (div_le_iff₀ hp).mp
    apply le_csInf ha
    rintro _ ⟨x,hx,rfl⟩
    exact (div_le_iff₀ hp).mpr (product h hx)
  have hp : 0 < sInf (potentials N D) := by
    obtain ⟨_,J,h,hv,rfl⟩ := hb
    have hg := hf _ ⟨J,h,hv,rfl⟩
    have hc : 0 ≤ cost N R J := by
      unfold cost
      apply add_nonneg <;> apply Finset.sum_nonneg <;> intros <;> positivity
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn hc]
  rw [mul_comm]
  apply (div_le_iff₀ hp).mp
  apply le_csInf hb
  intro b hm
  rw [div_le_iff₀ hp,mul_comm]
  exact hf _ hm
#print axioms optima
theorem optimumLower (hn : 0 < N) (hb : (flows N R).Nonempty) :
    (2:ℝ)^N / AntExact.D R N ≤ sInf (flows N R) := by
  apply le_csInf hb
  rintro _ ⟨J,h,_,rfl⟩
  exact AntFlow.lower h hn
#print axioms optimumLower
end AntPair
