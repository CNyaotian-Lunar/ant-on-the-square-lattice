import ExpPower
namespace Ant.Site
open Real Ant.BV
noncomputable section
def ArmDecay := ∃ C B η : ℝ, 0 < C ∧ 0 < B ∧ 0 < η ∧
  ∀ p ∈ Set.Ioo 0 pc, ∀ k : ℕ, law.real (arm p k) ≤
    C * exp (-(B * (pc-p) * ((k:ℝ)+1)^η))

theorem armPower (h : ArmDecay) : ArmBound := by
  obtain ⟨C,B,η,hc,hb,he,d⟩ := h
  obtain ⟨N,hN⟩ := exists_nat_gt (3/η)
  have e : 3 ≤ η * N := by linarith [(div_lt_iff₀ he).mp hN]
  have pn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨C * ((N:ℝ)/B)^N * 4,N,by positivity,?_⟩
  intro p hp n
  have l := sub_pos.mpr hp.2
  let D := C * ((N:ℝ)/(B*(pc-p)))^N
  have r (k : ℕ) : law.real (arm p k) ≤ D * (1/((k:ℝ)+1)^3) := by
    apply (d p hp k).trans
    have z := slowExp (N := N) (by exact_mod_cast pn) e (mul_pos hb l)
      (R := (k:ℝ)+1) (by simp)
    apply (mul_le_mul_of_nonneg_left z hc.le).trans
    unfold D
    exact le_of_eq (by ring)
  apply (cubicTotal (by unfold D; positivity) r n).trans
  unfold D
  rw [rpow_natCast,div_pow,div_pow,mul_pow]
  exact le_of_eq (by field_simp)
theorem fromDecay (hm : MomentLaw) (hu : UpperGrowth) (h : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  fromPowers hm hu (fromArms (armPower h))
#print axioms fromDecay
end
end Ant.Site
