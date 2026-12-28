import FiniteRank
noncomputable section
open MvPolynomial
namespace AntPole.Bounded
variable {K : Type*} [Field K]
local notation "A" => FractionRing (PowerSeries (Rat K))
set_option maxHeartbeats 1300000 in
lemma reducePoly {I : Type*} (x : I → A)
    (hi : ∀ q : MvPolynomial I (FractionRing (R K)), eval₂Hom entry x q = 0 → q = 0)
    (p : MvPolynomial I A) (hf : ∀ d ∈ p.support, FinitePoles (coeff d p))
    (hp : eval x p = 0) : p = 0 := by
  classical
  let g := fun d => if h : d ∈ p.support then Classical.choose (shift _ (hf d h)) else 0
  let q := ∑ d ∈ p.support, monomial d (g d)
  have eq : MvPolynomial.map entry q = p := by
    unfold q
    rw [map_sum]
    apply Eq.trans _ (as_sum p).symm
    apply Finset.sum_congr rfl
    intro d hd
    rw [map_monomial]
    unfold g
    rw [dif_pos hd,Classical.choose_spec (shift _ (hf d hd))]
  have hq : eval₂Hom entry x q = 0 := by
    change eval₂ entry x q = 0
    rw [eval₂_eq_eval_map,eq,hp]
  rw [← eq,hi _ hq,map_zero]

open Mixed PowerSeries Modulus Fourier
variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem onPoly (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) A)
    (hf : ∀ d ∈ p.support, FinitePoles (MvPolynomial.coeff d p))
    (he : eval (j ∘ mixed F g o N) p = 0) : p = 0 :=
  reducePoly _ (Bounded.independent_field F g hg hn hz N o hb h offset hh nonres E fresh growth) p hf he

open Modulus Fourier in
theorem rankPoly [DecidableEq K] (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) A,
    (∀ d ∈ p.support, FinitePoles (MvPolynomial.coeff d p)) →
    eval (j ∘ mixed F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p hf he
  exact reducePoly _ (FiniteRank.actual F g hg hn hz sml rank N o hb) p hf he
end AntPole.Bounded
#print axioms AntPole.Bounded.onPoly
#print axioms AntPole.Bounded.rankPoly
