import RelRing
noncomputable section
open PowerSeries
namespace AntPole.Relative
open Connect
variable {K α β γ : Type*} [Field K] [Region K] [Fintype β] [DecidableEq β] [DecidableEq γ]
  [Fintype γ] [DecidableEq α] [Fintype α]
attribute [local instance] ratChar
local instance rChar [CharZero K] : CharZero (R K) where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := Rat K)
    simpa only [map_natCast] using congrArg ((constantCoeff (R := Rat K)).comp incl) h
def picked (m : γ → ℕ) (u : γ → PowerSeries (Polynomial K))
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (R K)) (d r : ℕ) (b : β) (n : ℕ) :=
  coeff r (Minimal.grouped m (fun i => embed (u i)) ord d
    (Minimal.family (sub m u) ord (jets F o)) (MvPolynomial.map incl p) b n)

variable [CharZero K]
set_option maxHeartbeats 1200000 in
theorem bridge (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries (Polynomial K)) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, m i = m j → (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j)) :
    let v := Minimal.family (sub m u) ord (jets F o)
    (∃ p : MvPolynomial (β × γ × α) (R K),
      p ≠ 0 ∧ MvPolynomial.eval v (MvPolynomial.map incl p) = 0) →
    ∃ (p : MvPolynomial (β × γ × α) (R K)) (d r : ℕ) (B : β),
      let A := picked m u ord o F p d r
      let c := arrange o A
      p ≠ 0 ∧ MvPolynomial.eval v (MvPolynomial.map incl p) = 0 ∧
      (∃ t : Finset K, ∀ n ≥ r+1, ∀ x ∉ t, x ∉ Region.omitSet (K:=K) → New F n x → Reg x (∑ b ∈ Finset.range (o B+1), c n b * D^[b] (F n))) ∧
      (∀ n, c n (o B) = A B n) ∧ (∀ N : ℕ, ∃ k ≥ N, c (offset + h*k) (o B) ≠ 0) := by
  intro v rel
  let U := fun i => embed (u i)
  have e (i) : constantCoeff (U i) = ι (constantCoeff (u i)) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_zero_eq_constantCoeff]
    exact coeff_map _ _ _
  have hU (i) : constantCoeff (U i) ≠ 0 := by rw [e]; exact nz (hc i)
  have hsub : Function.Injective (fun i => X ^ m i * U i) := by
    intro i j he
    apply hg
    apply embed_injective
    simpa only [map_mul,map_pow,embed,map_X,U] using he
  have nr (i j) (he : m i = m j) : constantCoeff (U i)^h = constantCoeff (U j)^h →
      constantCoeff (U i) = constantCoeff (U j) := by
    rw [e,e,← map_pow ι,← map_pow ι]
    intro heq
    exact congrArg ι (nonres i j he (inj heq))
  obtain ⟨p,d,r,B,hp,hz,_,_,_,_,he,higher,late⟩ :=
    Minimal.from_relation (L := Rat K) (R := R K) incl incl_inj m hm U hU hsub ord ho o (jets F o)
      h offset hh nr rel
  let A := picked m u ord o F p d r
  change ∀ i, o B < o i → ∀ n > 0, A i n = 0 at higher
  change ∀ N, ∃ k ≥ N, A B (offset+h*k) ≠ 0 at late
  change ∀ n > r, coeff (d*n+r) (MvPolynomial.eval (Minimal.cut (sub m u) ord (jets F o) n)
       (MvPolynomial.map incl p)) + ∑ i, jets F o i n * A i n = 0 at he
  refine ⟨p,d,r,B,hp,hz,?_,fun n => arrange_at o hb A n B,?_⟩
  · obtain ⟨t,ht⟩ := eval_good p
    refine ⟨t,?_⟩
    intro n hn x hx out hnew
    have high : ∀ i, o B < o i → A i n = 0 := fun i hi => higher i hi n (by omega)
    change Reg x (∑ b ∈ Finset.range (o B+1), arrange o A n b * D^[b] (F n))
    rw [arrange_sum o A B high]
    have hneg := ht x hx out (Minimal.cut (sub m u) ord (jets F o) n)
      (fun i k => (cut_closed (F:=F) (n:=n) (sub m u) (sub_earlier m u) ord o i k).reg hnew.2) (d*n+r)
    have eq : coeff (d*n+r) (MvPolynomial.eval (Minimal.cut (sub m u) ord (jets F o) n)
        (MvPolynomial.map incl p)) + ∑ i, jets F o i n * A i n = 0 := he n hn
    rw [eq_neg_of_add_eq_zero_right eq]
    exact hneg.neg
  · intro N
    obtain ⟨k,hk,hne⟩ := late N
    refine ⟨k,hk,?_⟩
    rw [arrange_at o hb]
    exact hne

omit [CharZero K] in
theorem scalar_span (m : γ → ℕ) (u : γ → PowerSeries K)
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (R K)) (d r : ℕ) :
    let s := (Finset.univ.filter (fun i => m i = d)) ×ˢ (Finset.univ : Finset α)
    let U := fun i => constants (u i)
    let c := arrange o (picked m U ord o F p d r)
    ∃ Z : β × ↥s × ↥(Finset.antidiagonal r) → Rat K, ∀ n b, ∃ w, c n b = Comb Z w := by
  intro s U c
  let v := Minimal.family (sub m U) ord (jets F o)
  let A := fun i j => Truncation.derivAt v (i,j) (MvPolynomial.map incl p)
  let W := fun (j : γ × α) (l : ℕ) => C ((l : K)^ord j.2) * u j.1 ^ l
  have e : picked m U ord o F p d r =
      fun i l => coeff r (∑ j ∈ s, A i j * embed (constants (W j l))) := by
    funext i l
    unfold picked Minimal.grouped
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [SectionSeries.groupTerm,A,v,W,U,embed,constants,map_mul,map_pow,
      map_natCast]
  refine ⟨frame s A r,?_⟩
  intro n b
  unfold c
  rw [e]
  exact spans s A r o W n b

#print axioms scalar_span

set_option maxHeartbeats 900000 in
theorem independent (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries K) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, m i = m j → (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card) :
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
  have nr (i j) (hij : m i = m j) : constantCoeff (U i)^h = constantCoeff (U j)^h →
      constantCoeff (U i) = constantCoeff (U j) := by
    rw [e,e,← map_pow Polynomial.C,← map_pow Polynomial.C]
    intro heq
    exact congrArg Polynomial.C (nonres i j hij (Polynomial.C_injective heq))
  obtain ⟨p,d,r,B,_,_,⟨t,hp⟩,_,late⟩ :=
    bridge F m hm U hU hsub ord ho o hb h offset hh nr ⟨q,hn,he⟩
  let c := arrange o (picked m U ord o F p d r)
  obtain ⟨Z,hZ⟩ := scalar_span m u ord o F p d r
  obtain ⟨M,hM⟩ := uniform Z
  obtain ⟨N,hN⟩ := growth (M+t.card)
  obtain ⟨k,hk,hne⟩ := late (max N (r+1))
  have hk' : r+1 ≤ offset+h*k := le_trans ((le_max_right N _).trans hk)
    ((Nat.le_mul_of_pos_left k hh).trans (Nat.le_add_left _ _))
  classical
  have bound := hM (E k \ t) (F (offset+h*k)) (c (offset+h*k)) (o B)
    (fun b _ => hZ _ b) hne (fun a ha => (fresh k a (Finset.mem_sdiff.mp ha).1).1.1)
    (fun a ha => hp _ hk' a (Finset.mem_sdiff.mp ha).2 (fresh k a (Finset.mem_sdiff.mp ha).1).2 (fresh k a (Finset.mem_sdiff.mp ha).1).1)
  have hcard : (E k).card ≤ (E k \ t).card + t.card :=
    (Finset.card_le_card (show E k ⊆ (E k \ t) ∪ t from by
      intro x hx
      by_cases h : x ∈ t <;> simp [h,hx])).trans (Finset.card_union_le _ _)
  have := hN k ((le_max_left _ _).trans hk)
  omega


/-- No preselected orders, normalized units, or minimal relation are required. -/
theorem independent_series (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a ∧ a ∉ Region.omitSet (K:=K))
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card) :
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
  have nr (i j) (hij : m i = m j) :
      constantCoeff (u i) ^ h = constantCoeff (u j) ^ h →
      constantCoeff (u i) = constantCoeff (u j) := by
    simp only [u,constantCoeff_divXPowOrder]
    exact nonres i j hij
  have subeq : sub m (fun i => constants (u i)) = fun i => embed (constants (g i)) := by
    funext i
    have hi : X ^ m i * u i = g i := congrFun eh i
    rw [← hi]
    simp only [sub,constants,embed,map_mul,map_pow,map_X]
  have result := independent F m hm u h0 (by rw [eh]; exact hg) ord ho o hb h offset hh nr E fresh growth
  dsimp only at result
  rw [subeq] at result
  exact result

end AntPole.Relative
#print axioms AntPole.Relative.independent_series


