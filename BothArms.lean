import TopMark
namespace Ant.Site
open MeasureTheory Real Ant.BV
noncomputable section
def DarkDecay := ∃ C B η : ℝ, 0 < C ∧ 0 < B ∧ 0 < η ∧ ∀ p : unitInterval,
      pc < p.val → p.val < 1 → ∀ n : ℕ, 0 < n →
      darkProb p n ≤ C * exp (-(B * (p.val-pc) * (n:ℝ)^η))

theorem matchingBound (p : unitInterval) (N : ℕ) (hn : 0 < N) :
    law.real (miss p N) ≤ (N:ℝ)*darkProb p N := by
  have s : miss p N ⊆ ⋃ z ∈ foot N, darkEvent p N z := by
    intro u hu
    obtain ⟨z,hz,h⟩ := missArm (ω := config p u) hn hu
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,h⟩⟩
  have b : (foot N).card ≤ N := Finset.card_image_le.trans (Finset.card_range N).le
  exact (measureReal_mono s (measure_ne_top _ _)).trans ((unionDark p N _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (darkPos p N)))

theorem matchingRate (h : DarkDecay) : MissRate :=
  toMissRate darkProb darkPos darkDouble matchingBound h

theorem byBothArms (h : DarkDecay) (a : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) := byRates (matchingRate h) a
#print axioms matchingBound
#print axioms byBothArms
end
end Ant.Site
