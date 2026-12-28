import PoleField
import Mathlib.Algebra.Field.Subfield.Basic
noncomputable section
namespace AntPole.Bounded
open PowerSeries Mixed
variable {K : Type*} [Field K]
def finiteField (K : Type*) [Field K] : Subfield (FractionRing (PowerSeries (Rat K))) :=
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
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) ↥(finiteField K))
    (he : MvPolynomial.eval₂Hom (finiteField K).subtype
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 :=
  onFinite (finiteField K).subtype (fun a => (mem_field _).mp a.property) F g hg hn hz N o hb h offset hh nonres E fresh growth p he

open Modulus Fourier in
theorem fieldRank [DecidableEq K] (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) ↥(finiteField K),
    MvPolynomial.eval₂Hom (finiteField K).subtype
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p he
  exact FiniteRank.byRank (finiteField K).subtype (fun a => (mem_field _).mp a.property) F g hg hn hz sml rank N o hb p he

end AntPole.Bounded
#print axioms AntPole.Bounded.mem_field
#print axioms AntPole.Bounded.fieldAP
#print axioms AntPole.Bounded.fieldRank
