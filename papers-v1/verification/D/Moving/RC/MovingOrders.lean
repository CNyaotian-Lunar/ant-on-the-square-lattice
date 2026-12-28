import GermTest
noncomputable section
namespace AntPole.Moving
open Bounded Progressions Comp Differential Modulus PowerSeries
variable {γ : Type*} [Fintype γ] [DecidableEq γ]
set_option maxHeartbeats 1500000
theorem criterion (F : ℕ → Rat ℂ)
    (z : ℕ → ℂ) (test : Test z) (blocks : Blocks (Fintype.card γ) (fun n => New F n (z n)))
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum ℂ))
    (he : MvPolynomial.eval₂Hom (compositum ℂ).subtype (family F g) p = 0) : p = 0 := by
  classical
  apply fixed (compositum ℂ).subtype (family F g) _ p he
  intro m n q hq
  apply Comp.extend (jetsL F g (Fin.val : Fin m → ℕ) n) _ q hq
  rw [jets_eq]
  intro r hr
  exact reduceField (finiteField ℂ).subtype (fun b => (mem_field _).mp b.property) _
    (moving_field F g hg hn hz n (Fin.val : Fin m → ℕ) Fin.val_injective z test blocks) r hr

theorem T5 (F : ℕ → Rat ℂ)
    (ψ : ℂ → ℂ) (hm : MeromorphicAt ψ 0) (ht : Trans ψ)
    (blocks : Blocks (Fintype.card γ) (fun n => ψ (invN n) ∈ allNew F n))
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum ℂ))
    (he : MvPolynomial.eval₂Hom (compositum ℂ).subtype (family F g) p = 0) : p = 0 :=
  criterion F _ (germTest hm ht)
    (blocks.weaken le_rfl (Filter.Eventually.of_forall fun n => (allNew_iff F n _).mp))
    g hg hn hz p he
end AntPole.Moving
#print axioms AntPole.Moving.criterion
#print axioms AntPole.Moving.T5
