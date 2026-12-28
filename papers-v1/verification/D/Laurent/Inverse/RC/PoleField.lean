import Recip
noncomputable section
namespace AntPole.Bounded
open PowerSeries
variable {K : Type*} [Field K]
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
end AntPole.Bounded
#print axioms AntPole.Bounded.finite_iff
#print axioms AntPole.Bounded.FinitePoles.inv
