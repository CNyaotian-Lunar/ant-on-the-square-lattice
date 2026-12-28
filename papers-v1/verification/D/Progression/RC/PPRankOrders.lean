import PPAllOrders
import Mathlib.Algebra.MvPolynomial.Rename
noncomputable section
namespace AntPole.Progressions
open MvPolynomial
variable {γ B T : Type*} [Field B] [Field T]

theorem fixed (f : B →+* T) (v : ℕ × γ × ℕ → T)
    (hi : ∀ (m n : ℕ)
      (q : MvPolynomial (Fin m × γ × Fin n) B),
      eval₂Hom f (fun i => v (i.1.val,i.2.1,i.2.2.val)) q = 0 → q = 0)
    (p : MvPolynomial (ℕ × γ × ℕ) B) (hp : eval₂Hom f v p = 0) : p = 0 := by
  classical
  obtain ⟨t,q,rfl⟩ := exists_finset_rename p
  let m := t.sup Prod.fst + 1
  let n := t.sup (fun i => i.2.2) + 1
  let e : ↥t → Fin m × γ × Fin n := fun i =>
    (⟨i.val.1,Nat.lt_succ_of_le (Finset.le_sup (f:=Prod.fst) i.property)⟩,
     i.val.2.1,
     ⟨i.val.2.2,Nat.lt_succ_of_le (Finset.le_sup (f:=fun j => j.2.2) i.property)⟩)
  have inj : Function.Injective e := by
    intro i j he
    exact Subtype.ext (congrArg (fun z : Fin m × γ × Fin n =>
      (z.1.val,z.2.1,z.2.2.val)) he)
  have hz := hi m n (rename e q) (by
    rw [eval₂Hom_rename] at hp ⊢
    exact hp)
  have hq : q = 0 := rename_injective e inj (hz.trans (map_zero _).symm)
  rw [hq,map_zero]
open Modulus Fourier Bounded Comp Differential PowerSeries
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [DecidableEq γ] [Fintype γ]
set_option maxHeartbeats 1500000
theorem T4 (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (m : ℕ) (hm : 0 < m) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    Common D v m →
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K),
    eval₂Hom (compositum K).subtype (family F g) p = 0 → p = 0 := by
  classical
  intro D v cm sml rank p he
  have hv (i) : v i ≠ 0 := by
    have hc : constantCoeff (divXPowOrder (g i)) ≠ 0 :=
      mt constantCoeff_divXPowOrder_eq_zero_iff.mp (hn i)
    rw [constantCoeff_divXPowOrder] at hc
    exact hc
  apply fixed (compositum K).subtype (family F g) _ p he
  intro a n q hq
  apply Comp.extend (jetsL F g (Fin.val : Fin a → ℕ) n) _ q hq
  rw [jets_eq]
  intro r hr
  exact reduceField (finiteField K).subtype (fun b => (mem_field _).mp b.property) _
    (FiniteRank.rank_field F g hg hn hz n (Fin.val : Fin a → ℕ) Fin.val_injective
      m (unbounded m (allNew F)) hm sml (separated D v hv m hm cm) rank (allNew F)
      (fun i x hx => (allNew_iff F i x).mp hx)
      (fun _ h => (Finset.mem_filter.mp h).2)) r hr
end AntPole.Progressions
#print axioms AntPole.Progressions.T4
