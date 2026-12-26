import DriftPair
namespace Ant.Site
open Ant.Kaluza Ant.BV Finset
noncomputable section

theorem xPrimal (p : ℚ) (hp : 0 < p) (n : ℕ) :
    primal (renewal p) n = 1 + (XJ p n : ℝ) / (8^n * (p:ℝ)^2) := by
  have pos : 0 < (p:ℝ) := Rat.cast_pos.mpr hp
  induction n with
  | zero =>
    have e : (fun ω => flux ω * drift 0 ω) = mono [] 0 := by
      funext ω; simp [drift,mono]
    simp [primal,XJ,e,expectMono p [] 0 (by simp)]
  | succ n ih =>
    have e := diffA (renewal p) n
    rw [ih,rawRenew,fluxPair,pairQ,corrE] at e
    rw [xRec]
    push_cast at e ⊢
    rw [pow_succ] at e ⊢
    field_simp at e ⊢
    linarith

def EnergyFloor := ∃ C b : ℝ, 0 < C ∧ ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo pc 1 →
  ∀ n : ℕ, (8^n:ℝ)^2 * (C * ((q:ℝ)-pc)^b) ≤ (energyQ q (drift n) (8^n) : ℝ)

theorem energyGrowth (e : EnergyFloor) : UpperGrowth := by
  obtain ⟨C,b,c,h⟩ := e
  refine ⟨C,b,c,?_⟩
  intro q hq n
  have pos := pcSpec.1.trans_lt hq.1
  have p : 0 < q := Rat.cast_pos.mp pos
  have lt : q < 1 := by exact_mod_cast hq.2
  have ma := (actualMoments q p lt).1
  have each (i : ℕ) : C * ((q:ℝ)-pc)^b ≤ primal (renewal q) i := by
    have u := (h q hq i).trans (Rat.cast_le.mpr (driftEnergy p lt i))
    push_cast at u
    apply le_trans _ (show (q:ℝ)^2 * primal (renewal q) i ≤ primal (renewal q) i from
      mul_le_of_le_one_left (ma.pos _) (by nlinarith [hq.2]))
    rw [xPrimal q p]
    field_simp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (8:ℝ)^i)
    linarith
  unfold Means
  rw [← walkTotal q p]
  simpa using sum_le_sum (s := range n) (fun i _ => each i)

theorem byEnergy (e : EnergyFloor) (d : ArmDecay) :
    HasSum series pc ∧ Summable (fun n => |series n|) := byGeometry (energyGrowth e) d
#print axioms byEnergy
end
end Ant.Site
