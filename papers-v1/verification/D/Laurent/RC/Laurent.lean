import Embedding
noncomputable section
namespace AntPole.Laurent
open Connect Mixed PowerSeries
variable {K : Type*} [Field K]
variable (L : Type*) [Field L] [Algebra (PowerSeries K) L] [IsFractionRing (PowerSeries K) L]

def into : Rat L →+* FractionRing (PowerSeries (Rat K)) :=
  (JetField.lift (embed (K := K)) embed_injective).comp (includeRat K L)

lemma imageX :
    into (K := K) L (ι Polynomial.X) =
      algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) (C (ι Polynomial.X)) := by
  rw [into,RingHom.comp_apply,includeRat,ι,IsFractionRing.lift_algebraMap,
      poly,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,JetField.lift,
      IsFractionRing.lift_algebraMap,RingHom.comp_apply,embed,map_C]

lemma imageSeries (u : PowerSeries K) :
    into (K := K) L (ι (Polynomial.C (algebraMap (PowerSeries K) L u))) =
      algebraMap _ (FractionRing (PowerSeries (Rat K))) (embed (constants u)) := by
  rw [into,RingHom.comp_apply,includeRat,ι,IsFractionRing.lift_algebraMap,
    poly,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,coeffLift,IsFractionRing.lift_algebraMap,
    RingHom.comp_apply,JetField.lift,IsFractionRing.lift_algebraMap,RingHom.comp_apply]

open MvPolynomial in
lemma restrict {I : Type*} (x : I → FractionRing (PowerSeries (Rat K)))
    (hi : ∀ q : MvPolynomial I (Big K),
      eval₂Hom (JetField.lift (embed (K := K)) embed_injective) x q = 0 → q = 0)
    (p : MvPolynomial I (Rat L)) (hp : eval₂Hom (into (K := K) L) x p = 0) : p = 0 := by
  have he : eval₂Hom (JetField.lift (embed (K := K)) embed_injective) x
      (MvPolynomial.map (includeRat K L) p) = eval₂Hom (into (K := K) L) x p := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.map_C,eval₂Hom_C,eval₂Hom_C]; rfl
    | add p q ip iq => rw [map_add,map_add,ip,iq,map_add]
    | mul_X p i ip => rw [map_mul,map_mul,ip,MvPolynomial.map_X,eval₂Hom_X',map_mul,eval₂Hom_X']
  exact MvPolynomial.map_injective _ (includeRat K L).injective
    ((hi _ (he.trans hp)).trans (map_zero _).symm)

variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem independent (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (Rat L))
    (he : MvPolynomial.eval₂Hom (into (K := K) L)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 :=
  restrict L _ (independent_field F g hg hn hz N o hb h offset hh nonres E fresh growth) p he

open Modulus Fourier in
theorem byRank [DecidableEq K] (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (Rat L),
    MvPolynomial.eval₂Hom (into (K := K) L)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p he
  exact restrict L _ (Modulus.actual F g hg hn hz sml rank N o hb) p he

end AntPole.Laurent
#print axioms AntPole.Laurent.byRank
#print axioms AntPole.Laurent.imageX
#print axioms AntPole.Laurent.imageSeries
#print axioms AntPole.Laurent.independent
