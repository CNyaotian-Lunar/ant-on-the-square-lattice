import RelSparse
noncomputable section
namespace AntPole.Relative
open Comp Modulus PowerSeries Progressions Differential
variable {K γ : Type*} [Field K] [Region K]
set_option maxHeartbeats 1600000
abbrev larger (K : Type*) [Field K] [Region K] : Subfield (LS (LS K)) :=
  together atX (finiteField K).subtype
lemma rational (r : Rat K) : ∃ u, (finiteField K).subtype u = scalar r := by
  have h : C r ∈ finiteRing K := by
    obtain ⟨s,hs⟩ := Bounded.rational_safe r
    refine ⟨s,fun x hx _ k => ?_⟩
    rw [coeff_C]
    split
    · exact hs x hx
    · exact Bounded.reg_zero
  exact ⟨⟨scalar r,(mem_field _).mpr ⟨0,_,h,by rw [pow_zero,mul_one]; rfl⟩⟩,rfl⟩

set_option maxHeartbeats 950000
theorem extend {I : Type*} (x : I → LS (Rat K))
    (ind : ∀ q, MvPolynomial.eval₂Hom (finiteField K).subtype x q = 0 → q = 0)
    (p : MvPolynomial I ↥(larger K))
    (hp : MvPolynomial.eval₂Hom (larger K).subtype (base atX ∘ x) p = 0) : p = 0 :=
  transfer (I:=I) (R:=Rat K) (L:=LS K) (B:=↥(finiteField K)) (atX (K:=K)) (finiteField K).subtype (rational (K:=K)) x ind p hp


open Classical in
def remaining (F : ℕ → Rat K) (n : ℕ) :=
  (allNew F n).filter fun a => a ∉ Region.omitSet (K:=K)
lemma clean (F : ℕ → Rat K) (n : ℕ) (a : K) (h : a ∈ remaining F n) :
    New F n a ∧ a ∉ Region.omitSet (K:=K) := by
  classical
  exact ⟨(allNew_iff F n a).mp (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
variable [CharZero K]
theorem T1 (F : ℕ → Rat K) (h : ℕ) (hh : 0 < h) (s : ℤ) (grow : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (remaining F (index h s k)).card)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(larger K))
    (he : MvPolynomial.eval₂Hom (larger K).subtype (family F g) p = 0) : p = 0 := by
  classical
  obtain ⟨d,o,e⟩ := Progressions.shift h hh s
  let E := fun k => remaining F (o+h*k)
  have gt (M : ℕ) : ∃ N, ∀ k ≥ N, M < (E k).card := by
    obtain ⟨N,hN⟩ := grow M
    refine ⟨N,fun k hk => ?_⟩
    unfold E
    rw [← e]
    exact hN _ (by omega)
  apply boxes (larger K).subtype (family F g) _ p he
  intro t m n q hq
  let G := fun i : ↥t => g i.val
  apply Relative.extend (jetsL F G (Fin.val : Fin m → ℕ) n) _ q hq
  rw [jets_eq]
  exact fieldAP F G (hg.comp Subtype.val_injective) (fun i => hn i.val)
    (fun i => hz i.val) n (Fin.val : Fin m → ℕ) Fin.val_injective h o hh
    (fun i j => nonres i.val j.val) E (fun _ _ ha => clean _ _ _ ha) gt

variable [Region ℂ]
theorem T2 (F : ℕ → Rat ℂ) (hun : ∀ M : ℕ, ∃ k, M < (remaining F k).card)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (hp : ∀ i, Sparse.Pos (coeff (g i).order.toNat (g i)))
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(larger ℂ))
    (he : MvPolynomial.eval₂Hom (larger ℂ).subtype (family F g) p = 0) : p = 0 := by
  classical
  apply boxes (larger ℂ).subtype (family F g) _ p he
  intro t m n q hq
  let G := fun i : ↥t => g i.val
  apply Relative.extend (jetsL F G (Fin.val : Fin m → ℕ) n) _ q hq
  rw [jets_eq]
  intro r hr
  exact reduceField (finiteField ℂ).subtype (fun b => (mem_field _).mp b.property) _
    (SparseCase.sparse_field F G (hg.comp Subtype.val_injective) (fun i => hn i.val)
      (fun i => hz i.val) n (Fin.val : Fin m → ℕ) Fin.val_injective
      (fun i => hp i.val) (remaining F) (fun i x hx => clean F i x hx) hun) r hr
end AntPole.Relative
#print axioms AntPole.Relative.T2
#print axioms AntPole.Relative.T1
