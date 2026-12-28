import RelBridge
open PowerSeries JetFormula
noncomputable section
namespace AntPole.Relative
open Connect Mixed
variable {K : Type*} [Field K] [Region K]
lemma triLift {x y : ℕ → PowerSeries (Rat K)}
    (h : Tri.Triangular embed x y) : Tri.Triangular incl x y := by
  intro a
  obtain ⟨b,c,w,hb,hc,hw,he⟩ := h a
  have hi : Function.Injective (lift (K:=K)) :=
    fun _ _ e => embed_injective (congrArg incl e)
  refine ⟨lift b,lift c,w,(map_ne_zero_iff _ hi).mpr hb,(map_ne_zero_iff _ hi).mpr hc,?_,he⟩
  clear he
  induction hw with
  | zero => exact .zero
  | var j hj => exact .var j hj
  | add _ _ hu hv => exact .add hu hv
  | scale d _ hu => exact .scale (lift d) hu

variable {β γ : Type*} [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [CharZero K]

set_option maxHeartbeats 1000000 in
theorem mixedIndependent (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (R K))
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
      exact step _ hd _ _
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
    apply independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
      o hb h offset hh nonres E fresh growth q
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact hq

theorem independent_field (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (R K)))
    (he : MvPolynomial.eval₂Hom (JetField.lift (incl (K := K)) incl_inj)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (incl (K := K)) incl_inj (mixed F g o N) _ p he
  intro q hq
  apply mixedIndependent F g hg hn hz N o hb h offset hh nonres E fresh growth q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq
end AntPole.Relative
#print axioms AntPole.Relative.independent_field
