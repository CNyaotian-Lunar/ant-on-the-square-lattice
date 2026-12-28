import Force
noncomputable section
namespace AntPole.Moving
open Bounded Fourier PowerSeries Connect
variable {γ α β : Type*}
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
set_option maxHeartbeats 1300000 in
theorem independent (F : ℕ → Rat ℂ) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries ℂ) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (z : ℕ → ℂ) (test : Test z) (blocks : Blocks (Fintype.card γ) (fun n => New F n (z n))) :
    let U := fun i => constants (u i)
    let v := Minimal.family (sub m U) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (R ℂ),
      MvPolynomial.eval v (MvPolynomial.map incl p) = 0 → p = 0 := by
  intro U v q he
  by_contra hn
  have e (i) : constantCoeff (U i) = Polynomial.C (constantCoeff (u i)) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_zero_eq_constantCoeff]
    exact coeff_map _ _ _
  have hU (i) : constantCoeff (U i) ≠ 0 := by
    rw [e]
    exact (map_ne_zero_iff _ Polynomial.C_injective).mpr (hc i)
  have hsub : Function.Injective (fun i => X ^ m i * U i) := by
    intro i j hij
    apply hg
    apply PowerSeries.map_injective _ Polynomial.C_injective
    simpa only [map_mul,map_pow,constants,map_X,U] using hij
  have nr (i j) (_ : m i = m j) : constantCoeff (U i)^1 = constantCoeff (U j)^1 →
      constantCoeff (U i) = constantCoeff (U j) := by simp
  obtain ⟨p,d,r,B,_,_,⟨t,hp⟩,_,late⟩ :=
    Bounded.bridge F m hm U hU hsub ord ho o hb 1 0 Nat.one_pos nr ⟨q,hn,he⟩
  let c := arrange o (picked m U ord o F p d r)
  obtain ⟨Z,hZ⟩ := Bounded.scalar_span m u ord o F p d r
  let T := leads m (fun i => constantCoeff (u i)) d
  obtain ⟨Q,hQ⟩ := FiniteRank.represent m u hc ord o F p d r B
  have rep (n) : c n (o B) = ∑ x ∈ T, algebraMap ℂ (Rat ℂ) x ^ n * (Q x).eval (n : Rat ℂ) := by
    unfold c
    rw [arrange_at o hb]
    exact hQ n
  have hT (a) (ha : a ∈ T) : a ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact hc i
  have le : T.card ≤ Fintype.card γ :=
    Finset.card_image_le.trans (Finset.card_le_univ _)
  have zero := force Z F c (o B) hZ T hT Q rep z test _ le blocks t (r+1) hp
  obtain ⟨k,_,hne⟩ := late 0
  exact hne (zero _)

open JetFormula Mixed
set_option maxHeartbeats 1300000
theorem independent_series (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (z : ℕ → ℂ) (test : Test z) (blocks : Blocks (Fintype.card γ) (fun n => New F n (z n))) :
    let v := Minimal.family (fun i => embed (constants (g i))) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (R ℂ),
      MvPolynomial.eval v (MvPolynomial.map incl p) = 0 → p = 0 := by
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
  have subeq : sub m (fun i => constants (u i)) = fun i => embed (constants (g i)) := by
    funext i
    have hi : X ^ m i * u i = g i := congrFun eh i
    rw [← hi]
    simp only [sub,constants,embed,map_mul,map_pow,map_X]
  have result := AntPole.Moving.independent F m hm u h0 (by rw [eh]; exact hg) ord ho o hb z test blocks
  dsimp only at result
  rw [subeq] at result
  exact result


theorem moving_mixed (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (z : ℕ → ℂ) (test : Test z) (blocks : Blocks (Fintype.card γ) (fun n => New F n (z n)))
    (p : MvPolynomial (β × γ × Fin N) (R ℂ))
    (he : MvPolynomial.eval (mixed F g o N) (MvPolynomial.map incl p) = 0) : p = 0 := by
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
      exact JetFormula.step _ hd _ _
    have eq : y b i = (fun n => dy^[n] (x b i 0)) := by
      funext n
      unfold y
      rw [dx_iter]
      rfl
    rw [eq]
    exact Tri.triangular ι _ _ hs hi (dy_ne_zero _ h0 hi)
  apply Tri.change_jets incl N x y (fun b i => triLift (tr b i)) _ p
  · rw [← MvPolynomial.eval₂_eq_eval_map] at he
    exact he
  · intro q hq
    apply AntPole.Moving.independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
      o hb z test blocks q
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact hq


theorem moving_field (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (z : ℕ → ℂ) (test : Test z) (blocks : Blocks (Fintype.card γ) (fun n => New F n (z n)))
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (R ℂ)))
    (he : MvPolynomial.eval₂Hom (JetField.lift (incl (K := ℂ)) incl_inj)
      (algebraMap (PowerSeries (Rat ℂ)) (FractionRing (PowerSeries (Rat ℂ))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (incl (K := ℂ)) incl_inj (mixed F g o N) _ p he
  intro q hq
  apply moving_mixed F g hg hn hz N o hb z test blocks q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq


end AntPole.Moving
#print axioms AntPole.Moving.moving_field
