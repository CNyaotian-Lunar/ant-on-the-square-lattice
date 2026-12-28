import SparseOrders
noncomputable section
open PowerSeries
namespace AntPole.Relative
open Connect
open Bounded (Safe embedded)
class Region (K : Type*) where
  omitSet : Set K
variable {K : Type*} [Field K] [Region K]
def finiteRing (K : Type*) [Field K] [Region K] : Subring (PowerSeries (Rat K)) := by
  classical
  exact {
    carrier := {v | ∃ t : Finset K, ∀ z ∉ t, z ∉ Region.omitSet (K:=K) → Safe z v}
    zero_mem' := ⟨∅,fun z _ _ => by simpa using (embedded (z:=z) 0)⟩
    one_mem' := ⟨∅,fun z _ _ => by simpa using (embedded (z:=z) 1)⟩
    neg_mem' := by
      rintro v ⟨t,ht⟩
      refine ⟨t,fun z hz out k => ?_⟩
      rw [map_neg]
      exact (ht z hz out k).neg
    add_mem' := by
      rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,fun z hz out => (hs z (fun h => hz (Finset.mem_union_left _ h)) out).add
        (ht z (fun h => hz (Finset.mem_union_right _ h)) out)⟩
    mul_mem' := by
      rintro a b ⟨s,hs⟩ ⟨t,ht⟩
      exact ⟨s ∪ t,fun z hz out => (hs z (fun h => hz (Finset.mem_union_left _ h)) out).mul
        (ht z (fun h => hz (Finset.mem_union_right _ h)) out)⟩ }
abbrev R (K : Type*) [Field K] [Region K] := ↥(finiteRing K)
abbrev incl : R K →+* PowerSeries (Rat K) := (finiteRing K).subtype
lemma incl_inj : Function.Injective (incl (K:=K)) := Subtype.val_injective
def lift : PowerSeries (Polynomial K) →+* R K :=
  embed.codRestrict (finiteRing K) (fun p => ⟨∅, fun _ _ _ => embedded p⟩)

lemma eval_good {I : Type*} (p : MvPolynomial I (R K)) :
    ∃ t : Finset K, ∀ x ∉ t, x ∉ Region.omitSet (K:=K) → ∀ v : I → PowerSeries (Rat K), (∀ i, Safe x (v i)) →
      Safe x (MvPolynomial.eval v (MvPolynomial.map incl p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨t,ht⟩ := a.property
    refine ⟨t,fun x hx out v _ => ?_⟩
    rw [MvPolynomial.map_C,MvPolynomial.eval_C]
    exact ht x hx out
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun x hx out v hv => ?_⟩
    rw [map_add,map_add]
    exact (hs x (fun h => hx (Finset.mem_union_left _ h)) out v hv).add
      (ht x (fun h => hx (Finset.mem_union_right _ h)) out v hv)
  | mul_X p j hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨s,fun x hx out v hv => ?_⟩
    rw [map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.eval_X]
    exact (hs x hx out v hv).mul (hv j)
end AntPole.Relative
#print axioms AntPole.Relative.eval_good
