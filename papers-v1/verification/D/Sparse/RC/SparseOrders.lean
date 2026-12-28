import SparseField
noncomputable section
namespace AntPole.Sparse
open Bounded Progressions Comp Differential Modulus PowerSeries
variable {γ : Type*}
set_option maxHeartbeats 1600000
theorem T2 (F : ℕ → Rat ℂ) (hun : ∀ M : ℕ, ∃ k, M < (allNew F k).card)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (hp : ∀ i, Pos (coeff (g i).order.toNat (g i)))
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum ℂ))
    (he : MvPolynomial.eval₂Hom (compositum ℂ).subtype (family F g) p = 0) : p = 0 := by
  classical
  apply boxes (compositum ℂ).subtype (family F g) _ p he
  intro t m n q hq
  let G := fun i : ↥t => g i.val
  apply Comp.extend (jetsL F G (Fin.val : Fin m → ℕ) n) _ q hq
  rw [jets_eq]
  intro r hr
  exact reduceField (finiteField ℂ).subtype (fun b => (mem_field _).mp b.property) _
    (sparse_field F G (hg.comp Subtype.val_injective) (fun i => hn i.val)
      (fun i => hz i.val) n (Fin.val : Fin m → ℕ) Fin.val_injective
      (fun i => hp i.val) (allNew F) (fun i x hx => (allNew_iff F i x).mp hx) hun) r hr
end AntPole.Sparse
#print axioms AntPole.Sparse.T2
