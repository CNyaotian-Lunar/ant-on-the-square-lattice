import Criterion
noncomputable section
open PowerSeries
namespace AntPole.Bounded
open Connect
variable {K : Type*} [Field K] {z : K}
lemma reg_zero : Reg z 0 := by simpa using (Reg.poly z 0)
lemma reg_sum {I : Type*} (s : Finset I) (a : I → Rat K) (h : ∀ i ∈ s, Reg z (a i)) :
    Reg z (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact reg_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def Safe (z : K) (x : PowerSeries (Rat K)) :=
  ∀ k, Reg z (coeff k x)

lemma embedded (p : PowerSeries (Polynomial K)) : Safe z (embed p) :=
  fun k => Reg.poly z (coeff k p)

lemma Safe.add {x y : PowerSeries (Rat K)} (hx : Safe z x) (hy : Safe z y) :
    Safe z (x+y) := by
  intro k
  rw [map_add]
  exact (hx k).add (hy k)

lemma Safe.mul {x y : PowerSeries (Rat K)} (hx : Safe z x) (hy : Safe z y) :
    Safe z (x*y) := by
  intro k
  rw [coeff_mul]
  exact reg_sum _ _ (fun i _ => (hx i.1).mul (hy i.2))


def finiteRing (K : Type*) [Field K] : Subring (PowerSeries (Rat K)) := by
  classical
  exact {
    carrier := {v | ∃ t : Finset K, ∀ z ∉ t, Safe z v}
    zero_mem' := ⟨∅,fun z _ => by simpa using (embedded (z:=z) 0)⟩
    one_mem' := ⟨∅,fun z _ => by simpa using (embedded (z:=z) 1)⟩
    neg_mem' := by
      rintro v ⟨t,ht⟩
      refine ⟨t,fun z hz k => ?_⟩
      rw [map_neg]
      exact (ht z hz k).neg
    add_mem' := by
      rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,fun z hz => (hs z (fun h => hz (Finset.mem_union_left _ h))).add
        (ht z (fun h => hz (Finset.mem_union_right _ h)))⟩
    mul_mem' := by
      rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,fun z hz => (hs z (fun h => hz (Finset.mem_union_left _ h))).mul
        (ht z (fun h => hz (Finset.mem_union_right _ h)))⟩ }
abbrev R (K : Type*) [Field K] := ↥(finiteRing K)
abbrev incl : R K →+* PowerSeries (Rat K) := (finiteRing K).subtype
lemma incl_inj : Function.Injective (incl (K:=K)) := Subtype.val_injective
def lift : PowerSeries (Polynomial K) →+* R K :=
  embed.codRestrict (finiteRing K) (fun p => ⟨∅, fun _ _ => embedded p⟩)

lemma eval_good {I : Type*} (p : MvPolynomial I (R K)) :
    ∃ t : Finset K, ∀ x ∉ t, ∀ v : I → PowerSeries (Rat K), (∀ i, Safe x (v i)) →
      Safe x (MvPolynomial.eval v (MvPolynomial.map incl p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨t,ht⟩ := a.property
    refine ⟨t,fun x hx v _ => ?_⟩
    rw [MvPolynomial.map_C,MvPolynomial.eval_C]
    exact ht x hx
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun x hx v hv => ?_⟩
    rw [map_add,map_add]
    exact (hs x (fun h => hx (Finset.mem_union_left _ h)) v hv).add
      (ht x (fun h => hx (Finset.mem_union_right _ h)) v hv)
  | mul_X p j hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨s,fun x hx v hv => ?_⟩
    rw [map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.eval_X]
    exact (hs x hx v hv).mul (hv j)
end AntPole.Bounded
