import World
import Cylinder
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval

noncomputable section
namespace Ant.Site
open MeasureTheory
abbrev Marks := Point → unitInterval
def law : Measure Marks :=
  Measure.infinitePi (fun _ : Point => (volume : Measure unitInterval))
instance : IsProbabilityMeasure law := by unfold law; infer_instance
def config (p : unitInterval) (u : Marks) : Env := fun x => decide (u x ≤ p)

def allOn (p : unitInterval) (s : Finset Point) : Set Marks :=
  Set.pi (↑s : Set Point) (fun _ => Set.Iic p)

theorem measurableOn (p : unitInterval) (s : Finset Point) : MeasurableSet (allOn p s) :=
  (measurableSet_pi s.countable_toSet).mpr (.inl fun _ _ => measurableSet_Iic)

theorem probOn (p : unitInterval) (s : Finset Point) :
    law.real (allOn p s) = (p : ℝ)^s.card := by
  unfold Measure.real law allOn
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
  simp [unitInterval.volume_Iic, ENNReal.toReal_pow, ENNReal.toReal_ofReal p.property.1]

def Agrees (q : ℚ) (p : unitInterval) (f : Ant.Field) : Prop :=
  cyl f ∧ Integrable (fun u => (f (config p u) : ℝ)) law ∧
    (∫ u, (f (config p u) : ℝ) ∂law) = (expect q f : ℝ)

theorem basisLaw (q : ℚ) (p : unitInterval) (hp : (q : ℝ) = p.val)
    (s : List Point) (v : ℤ) (hs : s.Nodup) : Agrees q p (mono s v) := by
  refine ⟨⟨s,monoDepends s v⟩,?_⟩
  have event : (fun u => (mono s v (config p u) : ℝ)) =
      (allOn p s.toFinset).indicator (fun _ => (v : ℝ)) := by
    funext u
    have iff : lit (config p u) s = true ↔ u ∈ allOn p s.toFinset := by
      simp [lit,config,List.all_eq_true,allOn,Set.mem_pi]
    by_cases h : lit (config p u) s = true
    · simp [mono,h,Set.indicator,iff.mp h]
    · simp [mono,h,Set.indicator,mt iff.mpr h]
  rw [event]
  have meas := measurableOn p s.toFinset
  refine ⟨(integrable_const _).indicator meas,?_⟩
  rw [integral_indicator meas,setIntegral_const,probOn,expectMono q s v hs]
  simp [moment,hp,List.toFinset_card_of_nodup hs,mul_comm]

theorem agreesLaw (q : ℚ) (p : unitInterval) (hp : (q : ℝ) = p.val)
    (f : Ant.Field) (hf : cyl f) : Agrees q p f := by
  apply cylinderInduction _ (basisLaw q p hp) _ _ f hf
  · rintro g h ⟨cg,ig,eg⟩ ⟨ch,ih,eh⟩
    refine ⟨sumC cg ch,?_⟩
    have e := expectLin q cg ch 1 1
    simp only [one_mul,Int.cast_one] at e
    simp only [Int.cast_add,e,Rat.cast_add]
    exact ⟨ig.add ih,by rw [integral_add ig ih,eg,eh]⟩
  · rintro g h ⟨cg,ig,eg⟩ ⟨ch,ih,eh⟩
    refine ⟨cylPair cg ch (· - ·),?_⟩
    have e := expectLin q cg ch 1 (-1)
    simp only [one_mul,Int.cast_one,Int.cast_neg,neg_one_mul,← sub_eq_add_neg] at e
    simp only [Int.cast_sub,e,Rat.cast_sub]
    exact ⟨ig.sub ih,by rw [integral_sub ig ih,eg,eh]⟩

theorem annealed (q : ℚ) (p : unitInterval) (hp : (q : ℝ) = p.val) (n : ℕ) :
    (msd q n : ℝ) =
    (∫ u, (worldSum (config p u) n origin : ℝ) ∂law) / 8^n := by
  have e (ω : Env) : worldSum ω n origin = sq n ω := by
    rw [identify,show relative ω origin = ω from by funext y; simp [relative,origin]]
    simp [origin,pathSquares]
  simp only [e,(agreesLaw q p hp _ (sqC n)).2.2,msd,Y,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
#print axioms annealed
end Ant.Site
end
