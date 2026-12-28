import RelMixed
noncomputable section
open PowerSeries
namespace AntPole.Relative
variable {K : Type*} [Field K] [Region K]
abbrev j : PowerSeries (Rat K) →+* FractionRing (PowerSeries (Rat K)) := algebraMap _ _
abbrev entry : FractionRing (R K) →+* FractionRing (PowerSeries (Rat K)) :=
  JetField.lift incl incl_inj
def FinitePoles (z : FractionRing (PowerSeries (Rat K))) : Prop :=
  ∃ (m : ℕ) (u : PowerSeries (Rat K)), (∃ t : Finset K, ∀ x ∉ t, x ∉ Region.omitSet (K:=K) → Bounded.Safe x u) ∧
    z * (j X)^m = j u

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
lemma shift (z : FractionRing (PowerSeries (Rat K))) (hz : FinitePoles z) :
    ∃ w, entry w = z := by
  obtain ⟨m,u,hu,he⟩ := hz
  let a : R K := ⟨u,hu⟩
  let b : R K := lift X
  have hb : incl b = X := PowerSeries.map_X (ι (K:=K))
  let r := algebraMap (R K) (FractionRing (R K))
  have hr (v : R K) : entry (r v) = j (incl v) := by
    unfold entry JetField.lift r
    rw [IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨r a / (r b)^m,?_⟩
  rw [map_div₀,map_pow,hr,hr,hb]
  apply (div_eq_iff (pow_ne_zero m ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr X_ne_zero))).mpr
  exact he.symm


variable {L : Type*} [Field L]
open MvPolynomial
lemma reduceField (f : L →+* FractionRing (PowerSeries (Rat K)))
    (hf : ∀ l, FinitePoles (f l))
    {I : Type*} (x : I → FractionRing (PowerSeries (Rat K)))
    (hi : ∀ q : MvPolynomial I (FractionRing (R K)), eval₂Hom entry x q = 0 → q = 0)
    (p : MvPolynomial I L) (hp : eval₂Hom f x p = 0) : p = 0 := by
  let g := fun l => Classical.choose (shift (f l) (hf l))
  have eg (l) : entry (g l) = f l := Classical.choose_spec (shift (f l) (hf l))
  have hj := (entry (K:=K)).injective
  let e : L →+* FractionRing (R K) := {
    toFun := g
    map_one' := hj (by rw [eg,map_one,map_one])
    map_zero' := hj (by rw [eg,map_zero,map_zero])
    map_add' := fun a b => hj (by rw [eg,map_add (entry (K:=K)),eg,eg,map_add f])
    map_mul' := fun a b => hj (by rw [eg,map_mul (entry (K:=K)),eg,eg,map_mul f]) }
  have he : eval₂Hom entry x (MvPolynomial.map e p) = eval₂Hom f x p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.map_C,eval₂Hom_C,eval₂Hom_C]; exact eg a
    | add p q ip iq => rw [map_add,map_add,ip,iq,map_add]
    | mul_X p i ip => rw [map_mul,map_mul,ip,MvPolynomial.map_X,eval₂Hom_X',map_mul,eval₂Hom_X']
  exact MvPolynomial.map_injective _ e.injective
    ((hi _ (he.trans hp)).trans (map_zero _).symm)

open Mixed
variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem onFinite (f : L →+* FractionRing (PowerSeries (Rat K))) (hf : ∀ l, FinitePoles (f l)) (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) L)
    (he : MvPolynomial.eval₂Hom f
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 :=
  reduceField f hf _ (independent_field F g hg hn hz N o hb h offset hh nonres E fresh growth) p he


end AntPole.Relative
#print axioms AntPole.Relative.shift
#print axioms AntPole.Relative.onFinite

namespace AntPole.Relative
open PowerSeries
open Bounded (inverse_safe rational_safe)
variable {K : Type*} [Field K] [Region K]
lemma inverse_mem (v : PowerSeries (Rat K)) (hv : v ∈ finiteRing K) :
    v⁻¹ ∈ finiteRing K := by
  classical
  obtain ⟨t,ht⟩ := hv
  obtain ⟨s,hs⟩ := rational_safe (constantCoeff v)⁻¹
  exact ⟨t ∪ s,fun x hx out => inverse_safe (ht x (fun h => hx (Finset.mem_union_left _ h)) out)
    (hs x (fun h => hx (Finset.mem_union_right _ h)))⟩

lemma div_order_mem (v : PowerSeries (Rat K)) (hv : v ∈ finiteRing K) :
    divXPowOrder v ∈ finiteRing K := by
  obtain ⟨t,ht⟩ := hv
  refine ⟨t,fun x hx out k => ?_⟩
  rw [coeff_divXPowOrder]
  exact ht x hx out _
end AntPole.Relative
#print axioms AntPole.Relative.inverse_mem


namespace AntPole.Relative
open PowerSeries
variable {K : Type*} [Field K] [Region K]
local notation "Ambient" => FractionRing (PowerSeries (Rat K))
set_option maxHeartbeats 1100000

lemma fraction_poles (z : Ambient) (u v : PowerSeries (Rat K))
    (hu : u ∈ finiteRing K) (hv : v ∈ finiteRing K) (h0 : v ≠ 0)
    (he : z * j v = j u) : FinitePoles z := by
  let w := divXPowOrder v
  have hc : constantCoeff w ≠ 0 := mt constantCoeff_divXPowOrder_eq_zero_iff.mp h0
  have eq : X ^ v.order.toNat * w = v := X_pow_order_mul_divXPowOrder
  refine ⟨v.order.toNat,u * w⁻¹,(finiteRing K).mul_mem hu (inverse_mem w (div_order_mem v hv)),?_⟩
  calc
    _ = z * (j X)^v.order.toNat * (j w * j w⁻¹) := by
      rw [← map_mul,PowerSeries.mul_inv_cancel w hc,map_one,mul_one]
    _ = j (u * w⁻¹) := by
      rw [← mul_assoc, mul_assoc z,← map_pow,← map_mul,eq,he,map_mul]

theorem entry_poles (q : FractionRing (R K)) : FinitePoles (entry q) := by
  obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (A := R K) q
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hv
  have eq := (div_eq_iff ((map_ne_zero_iff _ (IsFractionRing.injective (R K) _)).mpr hn)).mp he
  apply fraction_poles _ (incl u) (incl v) u.property v.property ((map_ne_zero_iff (incl (K:=K)) incl_inj).mpr hn)
  have hr (a : R K) : entry (algebraMap (R K) (FractionRing (R K)) a) = j (incl a) := by
    unfold entry JetField.lift
    rw [IsFractionRing.lift_algebraMap]
    rfl
  rw [← hr,← hr,← map_mul,eq]

theorem finite_iff (z : Ambient) : FinitePoles z ↔ ∃ q, entry q = z :=
  ⟨shift z, by rintro ⟨q,rfl⟩; exact entry_poles q⟩

theorem FinitePoles.inv {z : Ambient} (hz : FinitePoles z) : FinitePoles z⁻¹ := by
  obtain ⟨q,rfl⟩ := shift _ hz
  rw [← map_inv₀]
  exact entry_poles _
end AntPole.Relative
#print axioms AntPole.Relative.finite_iff
#print axioms AntPole.Relative.FinitePoles.inv


namespace AntPole.Relative
open PowerSeries Mixed
variable {K : Type*} [Field K] [Region K]
def finiteField (K : Type*) [Field K] [Region K] : Subfield (FractionRing (PowerSeries (Rat K))) :=
  (entry (K:=K)).fieldRange
theorem mem_field (z : FractionRing (PowerSeries (Rat K))) :
    z ∈ finiteField K ↔ FinitePoles z := (finite_iff z).symm
variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem fieldAP (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) ↥(finiteField K))
    (he : MvPolynomial.eval₂Hom (finiteField K).subtype
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 :=
  onFinite (finiteField K).subtype (fun a => (mem_field _).mp a.property) F g hg hn hz N o hb h offset hh nonres E fresh growth p he


end AntPole.Relative
#print axioms AntPole.Relative.fieldAP
