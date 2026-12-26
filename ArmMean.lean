import Arm
import PowerCriterion
namespace Ant.Site
open MeasureTheory Finset
noncomputable section
def tailCost (p : ℝ) (n : ℕ) :=
  ∑ k ∈ range n, law.real (arm p k) * (2*(k:ℝ)+1)

theorem armMean (q : ℚ) (p : unitInterval) (hp : (q:ℝ) = p.val) (n : ℕ) :
    (msd q n : ℝ) ≤ tailCost p n := by
  have h (k : ℕ) : Integrable (cost p k) law :=
    (integrable_const _).indicator (armMeas p k)
  have g : Integrable (fun u => (worldSum (config p u) n origin : ℝ)) law := by
    have e (ω : Env) : worldSum ω n origin = sq n ω := by
      rw [identify,show relative ω origin = ω from by funext y; simp [relative,origin]]
      simp [origin,pathSquares]
    simp only [e]
    exact (agreesLaw q p hp _ (sqC n)).2.1
  rw [annealed q p hp,div_le_iff₀ (by positivity : (0:ℝ)<8^n),mul_comm]
  have s : Integrable (fun u => ∑ k ∈ range n, cost p k u) law :=
    integrable_finset_sum _ (fun k _ => h k)
  apply le_trans (integral_mono g (s.const_mul ((8:ℝ)^n)) (costBound p · n))
  rw [integral_const_mul,integral_finset_sum _ (fun k _ => h k)]
  apply le_of_eq
  congr 1
  unfold tailCost
  apply sum_congr rfl
  intro k _
  rw [cost,integral_indicator (armMeas _ _),setIntegral_const,smul_eq_mul]

def ArmBound := ∃ D a : ℝ, 0 < D ∧ ∀ p : ℝ, p ∈ Set.Ioo 0 pc →
  ∀ n : ℕ, tailCost p n ≤ D / (pc-p)^a
theorem fromArms (h : ArmBound) : LowerGrowth := by
  obtain ⟨D,a,d,e⟩ := h
  refine ⟨D,a,d,?_⟩
  intro q hq n
  exact (armMean q ⟨q,hq.1.le,hq.2.le.trans pcSpec.2.1⟩ rfl n).trans (e _ hq n)
#print axioms fromArms
end
end Ant.Site
