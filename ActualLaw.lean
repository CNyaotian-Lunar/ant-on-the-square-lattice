import RawMoment
import SingleMoment
namespace Ant.Site
open Ant.BV
noncomputable section
theorem realCorr : CorrLaw := by
  intro p hp lt
  constructor
  · intro i
    apply Rat.cast_nonneg.mpr
    rw [rawRenew]
    exact div_nonneg (rawStep hp lt i).1 (by positivity)
  · intro i
    apply Rat.cast_le.mpr
    rw [rawRenew,rawRenew,pow_succ (8:ℚ) (i+1)]
    field_simp
    linarith [(rawStep hp lt i).2.1]
  · intro i
    simp only [← Rat.cast_mul,Rat.cast_le]
    rw [rawRenew,rawRenew,rawRenew,show i+2+1 = i+1+1+1 from rfl,
      pow_succ (8:ℚ) (i+1+1),pow_succ (8:ℚ) (i+1)]
    field_simp
    linarith [(rawStep hp lt i).2.2]
theorem actualMoments : MomentLaw := singleMoment realCorr

theorem byGeometry (upper : UpperGrowth) (lower : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  fromDecay actualMoments upper lower
#print axioms actualMoments
#print axioms byGeometry
end
end Ant.Site
