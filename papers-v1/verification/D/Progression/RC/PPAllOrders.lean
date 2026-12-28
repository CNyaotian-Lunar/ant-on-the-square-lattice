import PPBoxes
noncomputable section
namespace AntPole.Progressions
open Comp Differential Bounded PowerSeries Modulus Mixed
variable {K γ : Type*} [Field K] [DecidableEq K]
set_option maxHeartbeats 950000
def family (F : ℕ → Rat K) (g : γ → PowerSeries K) (i : ℕ × γ × ℕ) :=
  base (R:=Rat K) (L:=LS K) (atX (K:=K)) ((partialY (K:=K)).extD^[i.2.2] ((partialX (K:=K)).extD^[i.1] (j (substituted (g i.2.1) F))))

variable [CharZero K]
set_option maxHeartbeats 1000000
theorem T1 (F : ℕ → Rat K) (h : ℕ) (hh : 0 < h) (s : ℤ) (grow : Growth F h s)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (p : MvPolynomial (ℕ × γ × ℕ) ↥(compositum K))
    (he : MvPolynomial.eval₂Hom (compositum K).subtype (family F g) p = 0) : p = 0 := by
  classical
  obtain ⟨d,o,e⟩ := shift h hh s
  let E := fun k => allNew F (o+h*k)
  have gt (M : ℕ) : ∃ N, ∀ k ≥ N, M < (E k).card := by
    obtain ⟨N,hN⟩ := grow M
    refine ⟨N,fun k hk => ?_⟩
    unfold E
    rw [← e]
    exact hN _ (by omega)
  apply boxes (compositum K).subtype (family F g) _ p he
  intro t m n q hq
  let G := fun i : ↥t => g i.val
  exact Comp.independentAP F G (hg.comp Subtype.val_injective) (fun i => hn i.val)
    (fun i => hz i.val) n (Fin.val : Fin m → ℕ) Fin.val_injective h o hh
    (fun i j => nonres i.val j.val) E (fun _ _ ha => (allNew_iff _ _ _).mp ha) gt q hq
end AntPole.Progressions
#print axioms AntPole.Progressions.T1
