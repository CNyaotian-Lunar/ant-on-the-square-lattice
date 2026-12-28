import CPTransfer
noncomputable section
namespace AntPole.Comp
open Bounded Differential PowerSeries
variable {K : Type*} [Field K]
def atX : Rat K →+* LS K :=
  JetField.lift Polynomial.coeToPowerSeries.ringHom (Polynomial.coe_injective K)
lemma atX_poly (p : Polynomial K) : atX (ι p) = push (p : PowerSeries K) := by
  rw [atX,JetField.lift,ι,IsFractionRing.lift_algebraMap]
  rfl
abbrev compositum (K : Type*) [Field K] : Subfield (LS (LS K)) :=
  together atX (finiteField K).subtype
lemma rational (r : Rat K) : ∃ u, (finiteField K).subtype u = scalar r := by
  have h : C r ∈ finiteRing K := by
    obtain ⟨s,hs⟩ := rational_safe r
    refine ⟨s,fun x hx k => ?_⟩
    rw [coeff_C]
    split
    · exact hs x hx
    · exact reg_zero
  exact ⟨⟨scalar r,Diff.series_mem _ h⟩,rfl⟩

set_option maxHeartbeats 950000
theorem extend {I : Type*} (x : I → LS (Rat K))
    (ind : ∀ q, MvPolynomial.eval₂Hom (finiteField K).subtype x q = 0 → q = 0)
    (p : MvPolynomial I ↥(compositum K))
    (hp : MvPolynomial.eval₂Hom (compositum K).subtype (base atX ∘ x) p = 0) : p = 0 :=
  transfer (I:=I) (R:=Rat K) (L:=LS K) (B:=↥(finiteField K)) (atX (K:=K)) (finiteField K).subtype (rational (K:=K)) x ind p hp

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
    (p : MvPolynomial (β × γ × Fin N) ↥(compositum K))
    (he : MvPolynomial.eval₂Hom (compositum K).subtype
      (base atX ∘ jetsL F g o N) p = 0) : p = 0 := by
  exact extend _ (Differential.independentAP F g hg hn hz N o hb h offset hh nonres E fresh growth) p he

open Modulus Fourier in
theorem independentRank [DecidableEq K] (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) ↥(compositum K),
    MvPolynomial.eval₂Hom (compositum K).subtype
      (base atX ∘ jetsL F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p he
  exact extend _ (Differential.independentRank F g hg hn hz sml rank N o hb) p he

end AntPole.Comp
#print axioms AntPole.Comp.atX_poly
#print axioms AntPole.Comp.independentAP
#print axioms AntPole.Comp.independentRank
