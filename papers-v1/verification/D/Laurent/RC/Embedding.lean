import Criterion
noncomputable section
namespace AntPole.Laurent
open Connect
variable {K : Type*} [Field K]
abbrev Base (K : Type*) [Field K] := PowerSeries (Polynomial K)
abbrev Big (K : Type*) [Field K] := FractionRing (Base K)
local notation "jK" => algebraMap (Base K) (Big K)

def collect : Polynomial (PowerSeries K) →+* Base K :=
  Polynomial.eval₂RingHom constants (PowerSeries.C Polynomial.X)

lemma coeff_collect (p : Polynomial (PowerSeries K)) (i n : ℕ) :
    (PowerSeries.coeff n (collect p)).coeff i = PowerSeries.coeff n (p.coeff i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Polynomial.coeff_add,hp,hq,Polynomial.coeff_add,map_add]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_C_mul_X_pow]
    unfold collect
    rw [map_mul,map_pow,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C,Polynomial.eval₂_X,← map_pow,PowerSeries.coeff_mul_C,
      constants,PowerSeries.coeff_map,Polynomial.coeff_C_mul_X_pow]
    split <;> simp

lemma collect_inj : Function.Injective (collect (K := K)) := by
  intro p q h
  ext i n
  rw [← coeff_collect,← coeff_collect,h]

variable (K) (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]
local notation "aK" => algebraMap (PowerSeries K) L

def coeffLift : L →+* Big K :=
  IsFractionRing.lift (g := (jK).comp constants)
    ((IsFractionRing.injective (Base K) (Big K)).comp (PowerSeries.map_injective _ Polynomial.C_injective))

def poly : Polynomial L →+* Big K :=
  Polynomial.eval₂RingHom (coeffLift K L) (jK (PowerSeries.C Polynomial.X))

lemma compatible (p : Polynomial (PowerSeries K)) :
    poly K L (Polynomial.map aK p) = jK (collect p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,hp,hq,map_add,map_add]
  | monomial k a =>
    rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    unfold poly collect
    simp only [map_mul,map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    rw [coeffLift,IsFractionRing.lift_algebraMap]
    rfl

lemma denominators (p : Polynomial L) : ∃ d : PowerSeries K, d ≠ 0 ∧
    ∃ q : Polynomial (PowerSeries K), Polynomial.C (aK d) * p = Polynomial.map aK q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d,hd,r,hr⟩ := hp
    obtain ⟨e,he,s,hs⟩ := hq
    refine ⟨d*e,mul_ne_zero hd he,Polynomial.C e*r+Polynomial.C d*s,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_C,← hr,← hs,map_mul,map_mul]
    ring
  | monomial k a =>
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (A := PowerSeries K) a
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have h := (div_eq_iff ((map_ne_zero_iff aK (IsFractionRing.injective _ _)).mpr hn)).mp he
    refine ⟨v,hn,Polynomial.monomial k u,?_⟩
    rw [Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial,← mul_assoc,← map_mul,mul_comm _ a,← h]

lemma poly_inj : Function.Injective (poly K L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨d,hd,q,hq⟩ := denominators K L p
  have he := compatible K L q
  rw [← hq,map_mul,hp,mul_zero] at he
  have hz : q = 0 := collect_inj (IsFractionRing.injective (Base K) (Big K)
    (by rw [← he,map_zero,map_zero]))
  rw [hz,Polynomial.map_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left ((map_ne_zero_iff _ Polynomial.C_injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hd))

def includeRat : Rat L →+* Big K := IsFractionRing.lift (poly_inj K L)
end AntPole.Laurent
#print axioms AntPole.Laurent.poly_inj
