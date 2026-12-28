import TrialActual
import Mathlib.Probability.ProductMeasure
open MeasureTheory AntCycle Classical
noncomputable section
namespace AntAbe
variable {p : ℝ}
def coin (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1-p) • Measure.dirac false

theorem normalized (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbabilityMeasure (coin p) := by
  constructor
  simp [coin,← ENNReal.ofReal_add hp (sub_nonneg.mpr hu)]

def Q (hp : 0 ≤ p) (hu : p ≤ 1) : Measure (Plane → Bool) :=
  letI : IsProbabilityMeasure (coin p) := normalized hp hu
  Measure.infinitePi (X:=fun _ : Plane => Bool) (fun _ => coin p)

theorem atom (hp : 0 ≤ p) (hu : p ≤ 1) (b : Bool) : (coin p).real {b} = bit p b := by
  cases b <;> simp [measureReal_def,coin,Set.indicator,bit,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]

theorem finite_law {I : Type} [Fintype I] [DecidableEq I] (hp : 0 ≤ p) (hu : p ≤ 1)
    (A : (I → Bool) → Prop) :
    letI : IsProbabilityMeasure (coin p) := normalized hp hu
    (Measure.pi (α:=fun _ : I => Bool) (fun _ => coin p)).real {w | A w} = avg p (hit A) := by
  letI : IsProbabilityMeasure (coin p) := normalized hp hu
  let μ := Measure.pi (α:=fun _ : I => Bool) (fun _ => coin p)
  have h (x : I → Bool) : μ.real {x} = mass p x := by
    rw [measureReal_def,← Set.univ_pi_singleton x]
    unfold μ
    rw [Measure.pi_pi,ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ => atom hp hu (x i)
  let s := Finset.univ.filter A
  have e : {w | A w} = ⋃ b ∈ s, ({b} : Set (I → Bool)) := by ext; simp [s]
  have hd : (↑s : Set (I → Bool)).PairwiseDisjoint (fun b => {b} : (I → Bool) → Set (I → Bool)) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  change μ.real _ = _
  rw [e,measureReal_biUnion_finset hd (fun b _ => measurableSet_singleton b)]
  simp only [h,s,Finset.sum_filter,avg,hit,mul_ite,mul_one,mul_zero]

theorem cylinder_law (hp : 0 ≤ p) (hu : p ≤ 1) (s : Finset Plane) (A : (↥s → Bool) → Prop) :
    (Q hp hu).real {w | A (fun z => w z.val)} = avg p (hit A) := by
  letI : IsProbabilityMeasure (coin p) := normalized hp hu
  change (Measure.infinitePi (X:=fun _ : Plane => Bool) (fun _ => coin p)).real
    (cylinder (α:=fun _ : Plane => Bool) s {w | A w}) = _
  rw [measureReal_def,Measure.infinitePi_cylinder _ (Set.toFinite _).measurableSet]
  exact finite_law hp hu A
end AntAbe
#print axioms AntAbe.cylinder_law
