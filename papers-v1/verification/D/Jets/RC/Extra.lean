import Mixed
noncomputable section
namespace JetField
open MvPolynomial
variable {R S I : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
local notation "aR" => algebraMap R (FractionRing R)
local notation "aS" => algebraMap S (FractionRing S)

lemma clear_poly (p : MvPolynomial I (FractionRing R)) :
    ∃ d : R, d ≠ 0 ∧ ∃ q : MvPolynomial I R, C (aR d) * p = map aR q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨u,v,hv,he⟩ := IsFractionRing.div_surjective (A := R) a
    have hn := mem_nonZeroDivisors_iff_ne_zero.mp hv
    have h := (div_eq_iff ((map_ne_zero_iff aR (IsFractionRing.injective R _)).mpr hn)).mp he
    exact ⟨v,hn,C u,by rw [map_C,← map_mul,mul_comm,← h]⟩
  | add p q ip iq =>
    obtain ⟨d,hd,r,hr⟩ := ip
    obtain ⟨e,he,s,hs⟩ := iq
    refine ⟨d*e,mul_ne_zero hd he,C e*r+C d*s,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,map_mul,map_C,map_C,← hr,← hs]
    ring
  | mul_X p i ip =>
    obtain ⟨d,hd,r,hr⟩ := ip
    exact ⟨d,hd,r*X i,by rw [← mul_assoc,hr,map_mul,map_X]⟩

def lift (f : R →+* S) (hf : Function.Injective f) : FractionRing R →+* FractionRing S :=
  IsFractionRing.lift (g := (aS).comp f) ((IsFractionRing.injective S _).comp hf)

theorem transfer (f : R →+* S) (hf : Function.Injective f) (x : I → S)
    (hi : ∀ q : MvPolynomial I R, eval₂Hom f x q = 0 → q = 0)
    (p : MvPolynomial I (FractionRing R))
    (he : eval₂Hom (lift f hf) (aS ∘ x) p = 0) : p = 0 := by
  obtain ⟨d,hd,q,hq⟩ := clear_poly p
  have eq : eval₂Hom (lift f hf) (aS ∘ x) (map aR q) = aS (eval₂Hom f x q) := by
    clear hq
    induction q using MvPolynomial.induction_on with
    | C a => rw [map_C,eval₂Hom_C,eval₂Hom_C,lift,IsFractionRing.lift_algebraMap]; rfl
    | add p q ip iq => rw [map_add,map_add,ip,iq,map_add,map_add]
    | mul_X p i ip => rw [map_mul,map_mul,ip,map_X,eval₂Hom_X',map_mul,map_mul,eval₂Hom_X']; rfl
  rw [← hq,map_mul,he,mul_zero] at eq
  have hz := hi q (IsFractionRing.injective S _ (by rw [← eq,map_zero]))
  rw [hz,map_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_left ((map_ne_zero_iff C (C_injective I (FractionRing R))).mpr
    ((map_ne_zero_iff aR (IsFractionRing.injective R _)).mpr hd))
end JetField

namespace AntPole.Mixed
open Connect PowerSeries
variable {K : Type*} [Field K] {β γ : Type*} [DecidableEq β] [Fintype β]
  [DecidableEq γ] [Fintype γ] [CharZero K]

theorem independent_field (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (PowerSeries (Polynomial K))))
    (he : MvPolynomial.eval₂Hom (JetField.lift (embed (K := K)) embed_injective)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (embed (K := K)) embed_injective (mixed F g o N) _ p he
  intro q hq
  apply independent F g hg hn hz N o hb h offset hh nonres E fresh growth q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq
end AntPole.Mixed
#print axioms AntPole.Mixed.independent_field
