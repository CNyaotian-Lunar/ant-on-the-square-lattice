import RankPole
noncomputable section
namespace AntPole.Fourier
open PowerSeries Connect JetFormula Mixed
variable {K γ α β : Type*} [Field K] [DecidableEq K] [CharZero K]
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

def leading (g : γ → PowerSeries K) (d : ℕ) :=
  leads (fun i => (g i).order.toNat) (fun i => coeff (g i).order.toNat (g i)) d

set_option maxHeartbeats 1300000
theorem independent_series (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (l : ℕ) (S : Finset ℕ) (hl : 0 < l)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) l))
    (sep : ∀ d, Separated (leading g d) l)
    (rank : ∀ d, RankOK (leading g d) l S)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ a ∈ E n, New F n a)
    (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < (E (l*k+s)).card) :
    let v := Minimal.family (fun i => embed (constants (g i))) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K)),
      MvPolynomial.eval v (MvPolynomial.map embed p) = 0 → p = 0 := by
  let m := fun i => (g i).order.toNat
  let u := fun i => divXPowOrder (g i)
  have h0 (i) : constantCoeff (u i) ≠ 0 :=
    mt constantCoeff_divXPowOrder_eq_zero_iff.mp (hn i)
  have eh : (fun i => X ^ m i * u i) = g := funext fun _ => X_pow_order_mul_divXPowOrder
  have hm (i) : 0 < m i := by
    apply Nat.pos_of_ne_zero
    intro e
    have hi := congrFun eh i
    rw [e,pow_zero,one_mul] at hi
    exact h0 i (by rw [hi,hz])
  have test : Test m (fun i => constantCoeff (u i)) l S := by
    simp only [u,constantCoeff_divXPowOrder]
    exact ⟨sml,sep,rank⟩
  have subeq : sub m (fun i => constants (u i)) = fun i => embed (constants (g i)) := by
    funext i
    have hi : X ^ m i * u i = g i := congrFun eh i
    rw [← hi]
    simp only [sub,constants,embed,map_mul,map_pow,map_X]
  have result := AntPole.Fourier.independent F m hm u h0 (by rw [eh]; exact hg) ord ho o hb l S hl test E fresh hun
  dsimp only at result
  rw [subeq] at result
  exact result


theorem rank_mixed (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (l : ℕ) (S : Finset ℕ) (hl : 0 < l)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) l))
    (sep : ∀ d, Separated (leading g d) l)
    (rank : ∀ d, RankOK (leading g d) l S)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ a ∈ E n, New F n a)
    (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < (E (l*k+s)).card)
    (p : MvPolynomial (β × γ × Fin N) (PowerSeries (Polynomial K)))
    (he : MvPolynomial.eval (mixed F g o N) (MvPolynomial.map embed p) = 0) : p = 0 := by
  let x := fun b i => jet (embed (constants (g i))) (jets F o b)
  let y := fun b i (n : ℕ) => dy^[n] (dx^[o b] (substituted (g i) F))
  have tr (b i) : Tri.Triangular embed (x b i) (y b i) := by
    have h0 : constantCoeff (constants (g i)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff,constants,coeff_map,coeff_zero_eq_constantCoeff,hz,map_zero]
    have hd : constantCoeff (embed (constants (g i))) = 0 := by
      rw [← coeff_zero_eq_constantCoeff,embed,coeff_map,coeff_zero_eq_constantCoeff,h0,map_zero]
    have hi : constants (g i) ≠ 0 := (map_ne_zero_iff constants
      (PowerSeries.map_injective _ Polynomial.C_injective)).mpr (hn i)
    have hs (a : ℕ) : embed (constants (g i)) * dy (x b i a) =
        embed (dy (constants (g i))) * x b i (a+1) := by
      rw [← dy_map]
      exact step _ hd _ _
    have eq : y b i = (fun n => dy^[n] (x b i 0)) := by
      funext n
      unfold y
      rw [dx_iter]
      rfl
    rw [eq]
    exact Tri.triangular ι _ _ hs hi (dy_ne_zero _ h0 hi)
  apply Tri.change_jets embed N x y tr _ p
  · rw [← MvPolynomial.eval₂_eq_eval_map] at he
    exact he
  · intro q hq
    apply AntPole.Fourier.independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
      o hb l S hl sml sep rank E fresh hun q
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact hq


theorem rank_field (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (l : ℕ) (S : Finset ℕ) (hl : 0 < l)
    (sml : ∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) l))
    (sep : ∀ d, Separated (leading g d) l)
    (rank : ∀ d, RankOK (leading g d) l S)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ a ∈ E n, New F n a)
    (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < (E (l*k+s)).card)
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (PowerSeries (Polynomial K))))
    (he : MvPolynomial.eval₂Hom (JetField.lift (embed (K := K)) embed_injective)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (embed (K := K)) embed_injective (mixed F g o N) _ p he
  intro q hq
  apply rank_mixed F g hg hn hz N o hb l S hl sml sep rank E fresh hun q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq

end AntPole.Fourier
#print axioms AntPole.Fourier.independent_series
#print axioms AntPole.Fourier.rank_mixed
#print axioms AntPole.Fourier.rank_field
