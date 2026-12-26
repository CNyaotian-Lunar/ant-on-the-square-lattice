import ArmVariance
namespace Ant.Site
open MeasureTheory Real Ant.BV
noncomputable section
def OpenGain := ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ n : ℕ,
  ∀ p : unitInterval, 0 < p.val → p.val < pc →
    VarianceGain p (bright origin n) (gain p (bright origin n) (block origin (n+1)))
      (B * ((n:ℝ)+1)^η)

def DarkGain := ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ x : Point, ∀ n : ℕ, 1 < n →
  ∀ p : unitInterval, pc < p.val → p.val < 1 →
    VarianceGain p (shade x n) (-gain p (shade x n) (block x (n-1))) (B * (n:ℝ)^η)

theorem gainLight (h : OpenGain) : ArmDecay := by
  obtain ⟨B,η,b,e,t⟩ := h
  refine ⟨1,B,η,zero_lt_one,b,e,?_⟩
  intro u hu n
  let p : unitInterval := ⟨u,hu.1.le,hu.2.le.trans pcSpec.2.1⟩
  apply (openDominated p n).trans
  have w := openSlope (brightLocal origin n) (B*((n:ℝ)+1)^η)
    (fun q l r => derivGain (t n q l r) (by positivity) (.inl (brightSmall q n))) p hu.1 hu.2
  rw [one_mul,mul_right_comm B (pc-u)]
  exact w

theorem gainDark (h : DarkGain) : DarkDecay := by
  obtain ⟨B,η,b,e,t⟩ := h
  refine ⟨exp B,B,η,exp_pos _,b,e,?_⟩
  intro p l r n hn
  apply ciSup_le
  intro x
  change prob p (shade x n) ≤ _
  by_cases k : 1 < n
  · have w := closedSlope (P := shade x n) (reachLocal x n) (B*(n:ℝ)^η)
      (fun q u v => derivGain (t x n k q u v) (by positivity)
        (.inr (shadeSmall q x n k))) p l r
    rw [mul_right_comm B (p.val-pc)]
    exact w.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr b.le))
  · have z : n = 1 := by omega
    apply (probLe _ _).trans
    rw [z,Nat.cast_one,Real.one_rpow,mul_one,← exp_add,one_le_exp_iff]
    nlinarith [mul_nonneg b.le pcSpec.1]
theorem byGains (a : OpenGain) (b : DarkGain) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byBothArms (gainDark b) (gainLight a)
#print axioms byGains
end
end Ant.Site
