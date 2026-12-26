import BoxLaw
namespace Ant.Site
open Real Ant.BV
noncomputable section

def Thick := ∃ d b : ℝ, 0 < d ∧ ∀ p : unitInterval, pc < p.val → p.val < 1 →
    ∀ M : ℕ, ∃ N ≥ M, 1/2 ≤ law.real (strongBox p N (d * (p.val-pc)^b))

theorem thickFloor (h : Thick) : EnergyFloor := by
  obtain ⟨d,b,hd,g⟩ := h
  refine ⟨d^2/16,b+b,by positivity,?_⟩
  intro q hq n
  let p : unitInterval := ⟨q,(pcSpec.1.trans hq.1.le),hq.2.le⟩
  have l : pc < p.val := hq.1
  obtain ⟨N,big,prob⟩ := g p l hq.2 (4*n+2)
  have e := robustMean q p rfl N n big (d*(p.val-pc)^b)
    (mul_pos hd (rpow_pos_of_pos (sub_pos.mpr l) b)).le _ (strongMeas _ _ _) (Set.Subset.refl _) prob
  rw [rpow_add (sub_pos.mpr hq.1)]
  apply le_trans _ e
  change _ ≤ (8^n:ℝ)^2 * ((d*((q:ℝ)-pc)^b)^2/16)
  exact le_of_eq (by ring)

theorem byBoxes (h : Thick) (a : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byEnergy (thickFloor h) a
#print axioms byBoxes
end
end Ant.Site
