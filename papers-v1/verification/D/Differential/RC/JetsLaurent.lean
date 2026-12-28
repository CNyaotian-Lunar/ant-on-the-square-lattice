import ClosedDiff
noncomputable section
namespace AntPole.Differential
open PowerSeries Mixed Bounded
variable {K : Type*} [Field K]
def jetsL {β γ : Type*} (F : ℕ → Rat K) (g : γ → PowerSeries K) (o : β → ℕ)
    (N : ℕ) (t : β × γ × Fin N) :=
  partialY.extD^[t.2.2.val] (partialX.extD^[o t.1] (j (substituted (g t.2.1) F)))

lemma jets_eq {β γ : Type*} (F : ℕ → Rat K) (g : γ → PowerSeries K) (o : β → ℕ) (N : ℕ) :
    jetsL F g o N = j ∘ mixed F g o N := funext (mixed_eq F g o N)
variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [CharZero K]
theorem independentAP (F : ℕ → Rat K)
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
      (jetsL F g o N) p = 0) : p = 0 := by
  rw [jets_eq] at he
  exact fieldAP F g hg hn hz N o hb h offset hh nonres E fresh growth p he

open Modulus Fourier in
theorem independentRank [DecidableEq K] (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) ↥(finiteField K),
    MvPolynomial.eval₂Hom (finiteField K).subtype
      (jetsL F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p he
  rw [jets_eq] at he
  exact fieldRank F g hg hn hz sml rank N o hb p he

end AntPole.Differential
#print axioms AntPole.Differential.independentAP
#print axioms AntPole.Differential.independentRank
