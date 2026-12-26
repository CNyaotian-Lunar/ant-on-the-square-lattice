import ThinCut
namespace Ant.Site
open MeasureTheory Real
noncomputable section
def miss (p : unitInterval) (N : ℕ) := {u : Marks | ¬crosses N (config p u) ∅}
theorem measMiss (p : unitInterval) (N : ℕ) : MeasurableSet (miss p N) :=
  finiteEvent p (square N) (fun ω => ¬crosses N ω ∅)
    (fun ω η he e t => e (crossLocal N η ω (fun x hx => (he x hx).symm) t))
theorem thinLoss (p q : unitInterval) (N : ℕ) (δ : ℝ) (l : q.val < 1) :
    (1-law.real (strongBox p N δ)) * (1-q.val)^(δ*N) ≤ law.real (miss (p*q) N) := by
  let B := strongBox p N δ
  have g := thinLawAll p q _ (failC N)
  have t : Bᶜ.indicator (fun _ => (1-q.val)^(δ*N)) ≤ innerMean p q (fails N) := by
    intro u
    by_cases h : u ∈ Bᶜ
    · rw [Set.indicator_of_mem h]
      change ¬robust N (config p u) δ at h
      unfold robust at h
      push_neg at h
      obtain ⟨D,_,lt,e⟩ := h
      apply le_trans _ (lossGiven p q N u D e)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr l)
        (sub_le_self _ q.property.1) lt.le
    · rw [Set.indicator_of_notMem h]
      apply integral_nonneg
      intro v
      unfold inside fails
      split <;> norm_num
  have e : evalAt (p*q) (fails N) = (miss (p*q) N).indicator (fun _ => (1:ℝ)) := by
    funext u
    by_cases h : crosses N (config (p*q) u) ∅ <;> simp [evalAt,fails,Set.indicator,miss,h]
  have a := integral_mono ((integrable_const _).indicator (strongMeas p N δ).compl)
    g.2.2.1 t
  rw [g.2.2.2,e,integral_indicator (measMiss _ _),setIntegral_const,smul_eq_mul,mul_one,
    integral_indicator (strongMeas p N δ).compl,setIntegral_const,smul_eq_mul,
    measureReal_compl (strongMeas _ _ _),measureReal_univ_eq_one] at a
  exact a
#print axioms thinLoss
end
end Ant.Site
