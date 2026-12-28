import FiniteRank
import Mathlib.RingTheory.PowerSeries.Inverse
noncomputable section
namespace AntPole.Bounded
open PowerSeries
variable {K : Type*} [Field K]

lemma inverse_safe {x : K} {v : PowerSeries (Rat K)} (hv : Safe x v)
    (hc : Reg x (constantCoeff v)⁻¹) : Safe x v⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact hc
    apply hc.neg.mul
    apply reg_sum
    intro i _
    split
    · exact (hv _).mul (ih _ (by assumption))
    · exact reg_zero

lemma rational_safe (a : Rat K) : ∃ t : Finset K, ∀ x ∉ t, Reg x a := by
  classical
  obtain ⟨p,q,hq,he⟩ := rep a
  refine ⟨q.roots.toFinset, fun x hx => ⟨p,q,?_,he⟩⟩
  intro eq
  exact hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr eq))

lemma inverse_mem (v : PowerSeries (Rat K)) (hv : v ∈ finiteRing K) :
    v⁻¹ ∈ finiteRing K := by
  classical
  obtain ⟨t,ht⟩ := hv
  obtain ⟨s,hs⟩ := rational_safe (constantCoeff v)⁻¹
  exact ⟨t ∪ s,fun x hx => inverse_safe (ht x (fun h => hx (Finset.mem_union_left _ h)))
    (hs x (fun h => hx (Finset.mem_union_right _ h)))⟩

lemma div_order_mem (v : PowerSeries (Rat K)) (hv : v ∈ finiteRing K) :
    divXPowOrder v ∈ finiteRing K := by
  obtain ⟨t,ht⟩ := hv
  refine ⟨t,fun x hx k => ?_⟩
  rw [coeff_divXPowOrder]
  exact ht x hx _
end AntPole.Bounded
#print axioms AntPole.Bounded.inverse_mem
