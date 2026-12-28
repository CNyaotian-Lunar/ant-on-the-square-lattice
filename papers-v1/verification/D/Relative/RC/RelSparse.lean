import RelField
noncomputable section
namespace AntPole.Relative
open Fourier
open PowerSeries Connect
variable {K γ α β : Type*} [Field K] [Region K] [DecidableEq K] [CharZero K]
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

attribute [local instance] AntPole.Fourier.ratChar
omit [Fintype β] in
lemma represent (m : γ → ℕ) (u : γ → PowerSeries K)
    (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (R K)) (d r : ℕ) (B : β) :
    let T := leads m (fun i => constantCoeff (u i)) d
    let A := picked m (fun i => constants (u i)) ord o F p d r
    ∃ Q : K → Polynomial (Rat K), ∀ n, A B n =
      ∑ x ∈ T, algebraMap K (Rat K) x ^ n * (Q x).eval (n : Rat K) := by
  intro T A
  let s := (Finset.univ.filter (fun i => m i = d)) ×ˢ (Finset.univ : Finset α)
  let U := fun i => constants (u i)
  let v := Minimal.family (sub m U) ord (jets F o)
  let H := fun j => Truncation.derivAt v (B,j) (MvPolynomial.map incl p)
  let g := fun j : γ × α => constantCoeff (u j.1)
  let P := fun j : γ × α => Polynomial.X ^ ord j.2 *
    Exponential.expansion (H j) (embed (U j.1)) r
  have mem (j : γ × α) (hj : j ∈ s) : g j ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mp hj).1
  have ce (j : γ × α) : constantCoeff (embed (U j.1)) = algebraMap K (Rat K) (g j) := by
    unfold U
    rw [← coeff_zero_eq_constantCoeff,embed,coeff_map,constants,coeff_map,coeff_zero_eq_constantCoeff]
    rfl
  refine ⟨fun a => ∑ j ∈ s with g j = a, P j, ?_⟩
  intro n
  unfold A picked Minimal.grouped
  rw [map_sum,← Finset.sum_fiberwise_of_maps_to (s := s) (t := T) (g := g) mem]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hn : constantCoeff (embed (U j.1)) ≠ 0 := by
    rw [ce]
    exact (map_ne_zero_iff _ (algebraMap K (Rat K)).injective).mpr (hc j.1)
  change coeff r (H j * (C ((n : Rat K)^ord j.2) * embed (U j.1)^n)) = _
  rw [mul_left_comm,coeff_C_mul,Exponential.binomial _ _ _ _ hn,ce,(Finset.mem_filter.mp hj).2]
  simp only [P,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
  ring

end AntPole.Relative
namespace AntPole.Relative.SparseCase
open Sparse (Pos eventual)
variable [Region ℂ]
open Fourier PowerSeries Connect
variable {γ α β : Type*}
  [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
set_option maxHeartbeats 1300000 in
theorem independent (F : ℕ → Rat ℂ) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries ℂ) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (hp0 : ∀ i, Pos (constantCoeff (u i)))
    (E : ℕ → Finset ℂ) (fresh : ∀ n, ∀ a ∈ E n, New F n a ∧ a ∉ Region.omitSet (K:=ℂ))
    (hun : ∀ M : ℕ, ∃ k, M < (E k).card) :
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
    Relative.bridge F m hm U hU hsub ord ho o hb 1 0 Nat.one_pos nr ⟨q,hn,he⟩
  let c := arrange o (picked m U ord o F p d r)
  obtain ⟨Z,hZ⟩ := Relative.scalar_span m u ord o F p d r
  obtain ⟨M,hM⟩ := uniform Z
  let T := leads m (fun i => constantCoeff (u i)) d
  obtain ⟨Q,hQ⟩ := Relative.represent m u hc ord o F p d r B
  have rep (n) : c n (o B) = ∑ x ∈ T, algebraMap ℂ (Rat ℂ) x ^ n * (Q x).eval (n : Rat ℂ) := by
    unfold c
    rw [arrange_at o hb]
    exact hQ n
  have bd (n) (hn : n ≥ r+1) (hne : c n (o B) ≠ 0) : (E n).card ≤ M+t.card := by
    have bound := hM (E n \ t) (F n) (c n) (o B) (fun b _ => hZ _ b) hne (fun a ha => (fresh n a (Finset.mem_sdiff.mp ha).1).1.1)
      (fun a ha => hp n hn a (Finset.mem_sdiff.mp ha).2 (fresh n a (Finset.mem_sdiff.mp ha).1).2 (fresh n a (Finset.mem_sdiff.mp ha).1).1)
    have hcard : (E n).card ≤ (E n \ t).card + t.card :=
      (Finset.card_le_card (show E n ⊆ (E n \ t) ∪ t from by
        intro x hx
        by_cases h : x ∈ t <;> simp [h,hx])).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨k,_,hne⟩ := late 0
  have pos (x) (hx : x ∈ T) : Pos x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hp0 i
  obtain ⟨N,hN⟩ := eventual T pos Q _ rep (0+1*k) hne
  let J := Finset.range (N+r+1)
  obtain ⟨n,hn⟩ := hun (M+t.card+J.sup (fun i => (E i).card))
  by_cases ha : n ∈ J
  · have : (E n).card ≤ J.sup (fun i => (E i).card) :=
      Finset.le_sup (f:=fun i => (E i).card) ha
    omega
  · have : N+r+1 ≤ n := le_of_not_gt (fun h => ha (Finset.mem_range.mpr h))
    have := bd n (by omega) (hN n (by omega))
    omega

open JetFormula Mixed
set_option maxHeartbeats 1300000
theorem independent_series (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (hp : ∀ i, Pos (coeff (g i).order.toNat (g i)))
    (E : ℕ → Finset ℂ) (fresh : ∀ n, ∀ a ∈ E n, New F n a ∧ a ∉ Region.omitSet (K:=ℂ))
    (hun : ∀ M : ℕ, ∃ k, M < (E k).card) :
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
  have test : ∀ i, Pos (constantCoeff (u i)) := by
    simp only [u,constantCoeff_divXPowOrder]
    exact hp
  have subeq : sub m (fun i => constants (u i)) = fun i => embed (constants (g i)) := by
    funext i
    have hi : X ^ m i * u i = g i := congrFun eh i
    rw [← hi]
    simp only [sub,constants,embed,map_mul,map_pow,map_X]
  have result := AntPole.Relative.SparseCase.independent F m hm u h0 (by rw [eh]; exact hg) ord ho o hb test E fresh hun
  dsimp only at result
  rw [subeq] at result
  exact result


theorem sparse_mixed (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (hp : ∀ i, Pos (coeff (g i).order.toNat (g i)))
    (E : ℕ → Finset ℂ) (fresh : ∀ n, ∀ a ∈ E n, New F n a ∧ a ∉ Region.omitSet (K:=ℂ))
    (hun : ∀ M : ℕ, ∃ k, M < (E k).card)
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
    apply AntPole.Relative.SparseCase.independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
      o hb hp E fresh hun q
    rw [← MvPolynomial.eval₂_eq_eval_map]
    exact hq


theorem sparse_field (F : ℕ → Rat ℂ)
    (g : γ → PowerSeries ℂ) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (N : ℕ) (o : β → ℕ) (hb : Function.Injective o)
    (hp : ∀ i, Pos (coeff (g i).order.toNat (g i)))
    (E : ℕ → Finset ℂ) (fresh : ∀ n, ∀ a ∈ E n, New F n a ∧ a ∉ Region.omitSet (K:=ℂ))
    (hun : ∀ M : ℕ, ∃ k, M < (E k).card)
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (R ℂ)))
    (he : MvPolynomial.eval₂Hom (JetField.lift (incl (K := ℂ)) incl_inj)
      (algebraMap (PowerSeries (Rat ℂ)) (FractionRing (PowerSeries (Rat ℂ))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (incl (K := ℂ)) incl_inj (mixed F g o N) _ p he
  intro q hq
  apply sparse_mixed F g hg hn hz N o hb hp E fresh hun q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq


end AntPole.Relative.SparseCase
#print axioms AntPole.Relative.SparseCase.sparse_field
