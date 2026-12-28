import Shift
noncomputable section
namespace AntPole.FiniteRank
open Bounded Fourier
open PowerSeries Connect
variable {K γ α β : Type*} [Field K] [DecidableEq K] [CharZero K]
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
set_option maxHeartbeats 1300000 in
theorem independent (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries K) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (l : ℕ) (S : Finset ℕ) (hl : 0 < l)
    (data : Test m (fun i => constantCoeff (u i)) l S)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ a ∈ E n, New F n a)
    (hun : ∀ s ∈ S, ∀ M : ℕ, ∃ k, M < (E (l*k+s)).card) :
    let U := fun i => constants (u i)
    let v := Minimal.family (sub m U) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (R K),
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
  obtain ⟨M,hM⟩ := uniform Z
  let T := leads m (fun i => constantCoeff (u i)) d
  have hT (x) (hx : x ∈ T) : x ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hc i
  obtain ⟨Q,hQ⟩ := represent m u hc ord o F p d r B
  have rep (n) : c n (o B) = ∑ x ∈ T, algebraMap K (Rat K) x ^ n * (Q x).eval (n : Rat K) := by
    unfold c
    rw [arrange_at o hb]
    exact hQ n
  have bd (n) (hn : n ≥ r+1) (hne : c n (o B) ≠ 0) : (E n).card ≤ M+t.card := by
    have bound := hM (E n \ t) (F n) (c n) (o B) (fun b _ => hZ _ b) hne (fun a ha => (fresh n a (Finset.mem_sdiff.mp ha).1).1)
      (fun a ha => hp n hn a (Finset.mem_sdiff.mp ha).2 (fresh n a (Finset.mem_sdiff.mp ha).1))
    have hcard : (E n).card ≤ (E n \ t).card + t.card :=
      (Finset.card_le_card (show E n ⊆ (E n \ t) ∪ t from by
        intro x hx
        by_cases h : x ∈ t <;> simp [h,hx])).trans (Finset.card_union_le _ _)
    omega
  have zero := annihilate T l S (data.sml d) hl hT (data.sep d) (data.rank d)
    Q (fun n => c n (o B)) rep (fun n => (E n).card) (M+t.card) (r+1) hun bd
  obtain ⟨k,_,hne⟩ := late 0
  exact hne (zero _)

open JetFormula Mixed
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
    ∀ p : MvPolynomial (β × γ × α) (R K),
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
  have test : Test m (fun i => constantCoeff (u i)) l S := by
    simp only [u,constantCoeff_divXPowOrder]
    exact ⟨sml,sep,rank⟩
  have subeq : sub m (fun i => constants (u i)) = fun i => embed (constants (g i)) := by
    funext i
    have hi : X ^ m i * u i = g i := congrFun eh i
    rw [← hi]
    simp only [sub,constants,embed,map_mul,map_pow,map_X]
  have result := AntPole.FiniteRank.independent F m hm u h0 (by rw [eh]; exact hg) ord ho o hb l S hl test E fresh hun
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
    apply AntPole.FiniteRank.independent_series F g hg hn hz (Fin.val : Fin N → ℕ) Fin.val_injective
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
    (p : MvPolynomial (β × γ × Fin N) (FractionRing (R K)))
    (he : MvPolynomial.eval₂Hom (JetField.lift (incl (K := K)) incl_inj)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0) : p = 0 := by
  apply JetField.transfer (incl (K := K)) incl_inj (mixed F g o N) _ p he
  intro q hq
  apply rank_mixed F g hg hn hz N o hb l S hl sml sep rank E fresh hun q
  rw [← MvPolynomial.eval₂_eq_eval_map]
  exact hq


open Modulus
theorem direct (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (E : ℕ → Finset K) (fresh : ∀ n, ∀ x ∈ E n, New F n x) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m E)) →
    ∀ {β : Type*} [DecidableEq β] [Fintype β] (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (FractionRing (R K)),
    MvPolynomial.eval₂Hom (JetField.lift (incl (K := K)) incl_inj)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 := by
  classical
  intro D v m sml rank β _ _ N o hb p he
  have hv (i) : v i ≠ 0 := by
    have hc : constantCoeff (divXPowOrder (g i)) ≠ 0 :=
      mt constantCoeff_divXPowOrder_eq_zero_iff.mp (hn i)
    rw [constantCoeff_divXPowOrder] at hc
    exact hc
  exact rank_field F g hg hn hz N o hb m (unbounded m E) (spec D v).1 sml
    (separated D v hv m (spec D v).1 (spec D v).2) rank E fresh
    (fun _ h => (Finset.mem_filter.mp h).2) p he
omit [CharZero K] in
theorem finite_new (F : ℕ → Rat K) (n : ℕ) :
    ∃ A : Finset K, ∀ x, x ∈ A ↔ New F n x := by
  classical
  obtain ⟨p,q,hq,eq⟩ := rep (F n)
  refine ⟨q.roots.toFinset.filter (New F n),?_⟩
  intro x
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hq]
  change q.eval x = 0
  by_contra hx
  exact h.1 ⟨p,q,hx,eq⟩
theorem actual (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ {β : Type*} [DecidableEq β] [Fintype β] (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) (FractionRing (R K)),
    MvPolynomial.eval₂Hom (JetField.lift (incl (K := K)) incl_inj)
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 :=
  direct F g hg hn hz (allNew F) (fun n x h => (allNew_iff F n x).mp h)


theorem byRank {L : Type*} [Field L] (f : L →+* FractionRing (PowerSeries (Rat K))) (hf : ∀ l, FinitePoles (f l)) (F : ℕ → Rat K) (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0) :
    let D := fun i => (g i).order.toNat
    let v := fun i => coeff (D i) (g i)
    let m := least D v
    (∀ d, ResidueRank.SML (Rat K) ↥(classes (leading g d) m)) →
    (∀ d, RankOK (leading g d) m (unbounded m (allNew F))) →
    ∀ (N : ℕ) (o : β → ℕ), Function.Injective o →
    ∀ p : MvPolynomial (β × γ × Fin N) L,
    MvPolynomial.eval₂Hom f
      (algebraMap (PowerSeries (Rat K)) (FractionRing (PowerSeries (Rat K))) ∘ mixed F g o N) p = 0 → p = 0 := by
  intro D v m sml rank N o hb p he
  exact reduceField f hf _ (actual F g hg hn hz sml rank N o hb) p he


end AntPole.FiniteRank
#print axioms AntPole.FiniteRank.byRank
