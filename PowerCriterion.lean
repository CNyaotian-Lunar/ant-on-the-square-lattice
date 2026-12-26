import EndLogs
namespace Ant.Site
open Ant.BV
noncomputable section

def UpperGrowth := ∃ C b : ℝ, 0 < C ∧ ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo pc 1 →
  ∀ n : ℕ, n * (C * ((q:ℝ)-pc)^b) ≤ Means q n

def LowerGrowth := ∃ D a : ℝ, 0 < D ∧ ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo 0 pc →
  ∀ n : ℕ, (msd q n : ℝ) ≤ D / (pc-(q:ℝ))^a

theorem fromPowers (lawM : MomentLaw) (hu : UpperGrowth) (hd : LowerGrowth) :
    HasSum series pc ∧ Summable (fun n => |series n|) := by
  obtain ⟨C,b,hc,e⟩ := hu
  obtain ⟨D,a,hd',t⟩ := hd
  apply walkCriterion lawM
  · apply byPowers (a := b) (b := 0) hc
    intro q hq n
    simpa only [scaleAt,Real.rpow_zero,mul_one] using e q hq n
  · apply byPowers (a := 2) (b := a) (C := 1/(4*D)) (by positivity)
    intro q hq n
    have pos : 0 < (q:ℝ) := hq.1
    have rp := Real.rpow_pos_of_pos (sub_pos.mpr hq.2) a
    apply le_trans (mul_le_mul_of_nonneg_left (t q hq n) (by positivity : 0 ≤ 4/(q:ℝ)^2))
    simp only [scaleAt,sub_zero,Real.rpow_two]
    apply le_of_eq
    field_simp
#print axioms fromPowers
end
end Ant.Site
