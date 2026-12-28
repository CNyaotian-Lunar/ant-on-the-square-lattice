import Minimal
import PoleLink

noncomputable section
open PowerSeries
namespace AntPole
namespace Connect
variable {K : Type*} [Field K] {F : ℕ → Rat K} {n : ℕ}

abbrev embed : PowerSeries (Polynomial K) →+* PowerSeries (Rat K) := PowerSeries.map ι

theorem embed_injective : Function.Injective (embed (K := K)) :=
  PowerSeries.map_injective _ inj

lemma past_zero : Past F n 0 := by simpa using (Past.poly (F := F) (n := n) 0)
lemma past_one : Past F n 1 := by simpa using (Past.poly (F := F) (n := n) 1)
lemma past_nat (j : ℕ) : Past F n j := by simpa using (Past.poly (F := F) (n := n) j)

lemma past_iter (b : ℕ) {j : ℕ} (hj : j < n) : Past F n (D^[b] (F j)) := by
  induction b with
  | zero => exact Past.prev hj
  | succ b ih => rw [Function.iterate_succ_apply']; exact ih.diff

lemma past_pow {x : Rat K} (hx : Past F n x) (a : ℕ) : Past F n (x^a) := by
  induction a with
  | zero => rw [pow_zero]; exact past_one
  | succ a ih => rw [pow_succ]; exact ih.mul hx

lemma past_sum {I : Type*} (s : Finset I) (a : I → Rat K) (h : ∀ i ∈ s, Past F n (a i)) :
    Past F n (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact past_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def Earlier (F : ℕ → Rat K) (n : ℕ) (x : PowerSeries (Rat K)) :=
  ∀ k, Past F n (coeff k x)

lemma embedded (p : PowerSeries (Polynomial K)) : Earlier F n (embed p) :=
  fun k => Past.poly (coeff k p)

lemma const {x : Rat K} (hx : Past F n x) : Earlier F n (C x) := by
  intro k
  rw [coeff_C]
  split
  · exact hx
  · exact past_zero

lemma Earlier.add {x y : PowerSeries (Rat K)} (hx : Earlier F n x) (hy : Earlier F n y) :
    Earlier F n (x+y) := by
  intro k
  rw [map_add]
  exact (hx k).add (hy k)

lemma Earlier.mul {x y : PowerSeries (Rat K)} (hx : Earlier F n x) (hy : Earlier F n y) :
    Earlier F n (x*y) := by
  intro k
  rw [coeff_mul]
  exact past_sum _ _ (fun i _ => (hx i.1).mul (hy i.2))

lemma Earlier.pow {x : PowerSeries (Rat K)} (hx : Earlier F n x) (a : ℕ) :
    Earlier F n (x^a) := by
  induction a with
  | zero => rw [pow_zero,← map_one (embed (K := K))]; exact embedded _
  | succ a ih => rw [pow_succ]; exact ih.mul hx

lemma eval_closed {I : Type*} (X : I → PowerSeries (Rat K)) (hx : ∀ i, Earlier F n (X i))
    (p : MvPolynomial I (PowerSeries (Polynomial K))) :
    Earlier F n (MvPolynomial.eval X (MvPolynomial.map embed p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C,MvPolynomial.eval_C]; exact embedded _
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.eval_X]
    exact hp.mul (hx j)

variable {α β γ : Type*}

def jets (F : ℕ → Rat K) (o : β → ℕ) (b : β) (j : ℕ) := D^[o b] (F j)

theorem cut_closed (g : γ → PowerSeries (Rat K)) (hg : ∀ i, Earlier F n (g i))
    (ord : α → ℕ) (o : β → ℕ) (i : β × γ × α) :
    Earlier F n (Minimal.cut g ord (jets F o) n i) := by
  intro k
  rw [Minimal.cut,map_sum]
  apply past_sum
  intro j hj
  exact ((const ((past_pow (past_nat j) (ord i.2.2)).mul
    (past_iter (o i.1) (Finset.mem_range.mp hj)))).mul ((hg i.2.1).pow j)) k

theorem past_coeff (g : γ → PowerSeries (Rat K)) (hg : ∀ i, Earlier F n (g i))
    (ord : α → ℕ) (o : β → ℕ)
    (p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K))) (k : ℕ) :
    Past F n (coeff k (MvPolynomial.eval (Minimal.cut g ord (jets F o) n)
      (MvPolynomial.map embed p))) :=
  eval_closed _ (cut_closed g hg ord o) p k

#print axioms embed_injective
#print axioms past_coeff

variable [Fintype β]

def arrange (o : β → ℕ) (A : β → ℕ → Rat K) (n b : ℕ) : Rat K :=
  ∑ i, if o i = b then A i n else 0

lemma arrange_at (o : β → ℕ) (ho : Function.Injective o)
    (A : β → ℕ → Rat K) (n : ℕ) (b : β) :
    arrange o A n (o b) = A b n := by
  classical
  simp [arrange,ho.eq_iff]

lemma arrange_sum (o : β → ℕ) (A : β → ℕ → Rat K) (B : β)
    (upper : ∀ i, o B < o i → A i n = 0) :
    ∑ b ∈ Finset.range (o B + 1), arrange o A n b * D^[b] (F n) =
    ∑ i, jets F o i n * A i n := by
  simp only [arrange,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq]
  split
  · exact mul_comm _ _
  · rename_i h
    rw [Finset.mem_range] at h
    rw [upper i (by omega),mul_zero]

variable [CharZero K]
local instance ratChar : CharZero (Rat K) where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := K)
    apply (algebraMap K (Rat K)).injective
    simpa only [map_natCast] using h

local instance srcChar : CharZero (PowerSeries (Polynomial K)) where
  cast_injective := by
    intro m n h
    apply Nat.cast_injective (R := Polynomial K)
    simpa only [map_natCast] using congrArg (constantCoeff (R := Polynomial K)) h

variable [DecidableEq β] [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α]

def sub (m : γ → ℕ) (u : γ → PowerSeries (Polynomial K)) (i : γ) :=
  X ^ m i * embed (u i)

omit [CharZero K] [DecidableEq γ] [Fintype γ] in
lemma sub_earlier (m : γ → ℕ) (u : γ → PowerSeries (Polynomial K)) (i : γ) :
    Earlier F n (sub m u i) := by
  have e : sub m u i = embed (X^m i * u i) := by
    simp only [sub,map_mul,map_pow,embed,map_X]
  rw [e]
  exact embedded _

def extracted (m : γ → ℕ) (u : γ → PowerSeries (Polynomial K))
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K))) (d r : ℕ) (b : β) (n : ℕ) :=
  coeff r (Minimal.grouped m (fun i => embed (u i)) ord d
    (Minimal.family (sub m u) ord (jets F o)) (MvPolynomial.map embed p) b n)

set_option maxHeartbeats 1200000 in
theorem bridge (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries (Polynomial K)) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, m i = m j → (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j)) :
    let v := Minimal.family (sub m u) ord (jets F o)
    (∃ p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K)),
      p ≠ 0 ∧ MvPolynomial.eval v (MvPolynomial.map embed p) = 0) →
    ∃ (p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K))) (d r : ℕ) (B : β),
      let A := extracted m u ord o F p d r
      let c := arrange o A
      p ≠ 0 ∧ MvPolynomial.eval v (MvPolynomial.map embed p) = 0 ∧
      (∀ n ≥ r+1, Past F n (∑ b ∈ Finset.range (o B+1), c n b * D^[b] (F n))) ∧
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
    Minimal.from_relation (L := Rat K) (R := PowerSeries (Polynomial K)) embed embed_injective m hm U hU hsub ord ho o (jets F o)
      h offset hh nr rel
  let A := extracted m u ord o F p d r
  change ∀ i, o B < o i → ∀ n > 0, A i n = 0 at higher
  change ∀ N, ∃ k ≥ N, A B (offset+h*k) ≠ 0 at late
  change ∀ n > r, coeff (d*n+r) (MvPolynomial.eval (Minimal.cut (sub m u) ord (jets F o) n)
       (MvPolynomial.map embed p)) + ∑ i, jets F o i n * A i n = 0 at he
  refine ⟨p,d,r,B,hp,hz,?_,fun n => arrange_at o hb A n B,?_⟩
  · intro n hn
    have high : ∀ i, o B < o i → A i n = 0 := fun i hi => higher i hi n (by omega)
    change Past F n (∑ b ∈ Finset.range (o B+1), arrange o A n b * D^[b] (F n))
    rw [arrange_sum o A B high]
    have hneg := past_coeff (F := F) (n := n) (sub m u) (sub_earlier m u) ord o p (d*n+r)
    have eq : coeff (d*n+r) (MvPolynomial.eval (Minimal.cut (sub m u) ord (jets F o) n)
        (MvPolynomial.map embed p)) + ∑ i, jets F o i n * A i n = 0 := he n hn
    rw [eq_neg_of_add_eq_zero_right eq]
    exact hneg.neg
  · intro N
    obtain ⟨k,hk,hne⟩ := late N
    refine ⟨k,hk,?_⟩
    rw [arrange_at o hb]
    exact hne

end Connect
end AntPole
#print axioms AntPole.Connect.bridge

namespace AntPole.Connect
variable {K β J : Type*} [Field K] [Fintype β]

def frame (s : Finset J) (A : β → J → PowerSeries (Rat K)) (r : ℕ)
    (t : β × ↥s × ↥(Finset.antidiagonal r)) : Rat K :=
  coeff t.2.2.val.1 (A t.1 t.2.1.val)

def constants : PowerSeries K →+* PowerSeries (Polynomial K) := PowerSeries.map Polynomial.C

theorem spans (s : Finset J) (A : β → J → PowerSeries (Rat K)) (r : ℕ)
    (o : β → ℕ) (W : J → ℕ → PowerSeries K) (n b : ℕ) :
    ∃ w, arrange o (fun i l => coeff r (∑ j ∈ s, A i j * embed (constants (W j l)))) n b =
      Comb (frame s A r) w := by
  refine ⟨fun t => if o t.1 = b then coeff t.2.2.val.2 (W t.2.1.val n) else 0,?_⟩
  unfold arrange Comb
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : o i = b
  · dsimp only
    rw [if_pos h,map_sum,Fintype.sum_prod_type,← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_mul,← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro t _
    simp only [h,if_true,frame,embed,constants,coeff_map]
    exact mul_comm _ _
  · simp [h]

variable {α γ : Type*} [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype α] [DecidableEq α]

theorem scalar_span (m : γ → ℕ) (u : γ → PowerSeries K)
    (ord : α → ℕ) (o : β → ℕ) (F : ℕ → Rat K)
    (p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K))) (d r : ℕ) :
    let s := (Finset.univ.filter (fun i => m i = d)) ×ˢ (Finset.univ : Finset α)
    let U := fun i => constants (u i)
    let c := arrange o (extracted m U ord o F p d r)
    ∃ Z : β × ↥s × ↥(Finset.antidiagonal r) → Rat K, ∀ n b, ∃ w, c n b = Comb Z w := by
  intro s U c
  let v := Minimal.family (sub m U) ord (jets F o)
  let A := fun i j => Truncation.derivAt v (i,j) (MvPolynomial.map embed p)
  let W := fun (j : γ × α) (l : ℕ) => C ((l : K)^ord j.2) * u j.1 ^ l
  have e : extracted m U ord o F p d r =
      fun i l => coeff r (∑ j ∈ s, A i j * embed (constants (W j l))) := by
    funext i l
    unfold extracted Minimal.grouped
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

variable [CharZero K]
attribute [local instance] ratChar srcChar

set_option maxHeartbeats 900000 in
theorem independent (F : ℕ → Rat K) (m : γ → ℕ) (hm : ∀ i, 0 < m i)
    (u : γ → PowerSeries K) (hc : ∀ i, constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, m i = m j → (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card) :
    let U := fun i => constants (u i)
    let v := Minimal.family (sub m U) ord (jets F o)
    ∀ p : MvPolynomial (β × γ × α) (PowerSeries (Polynomial K)),
      MvPolynomial.eval v (MvPolynomial.map embed p) = 0 → p = 0 := by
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
  obtain ⟨p,d,r,B,_,_,hp,_,late⟩ :=
    bridge F m hm U hU hsub ord ho o hb h offset hh nr ⟨q,hn,he⟩
  let c := arrange o (extracted m U ord o F p d r)
  obtain ⟨Z,hZ⟩ := scalar_span m u ord o F p d r
  obtain ⟨M,hM⟩ := uniform Z
  obtain ⟨N,hN⟩ := growth M
  obtain ⟨k,hk,hne⟩ := late (max N (r+1))
  have hk' : r+1 ≤ offset+h*k := le_trans ((le_max_right N _).trans hk)
    ((Nat.le_mul_of_pos_left k hh).trans (Nat.le_add_left _ _))
  have bound := hM (E k) (F (offset+h*k)) (c (offset+h*k)) (o B)
    (fun b _ => hZ _ b) hne (fun a ha => (fresh k a ha).1)
    (fun a ha => (hp _ hk').reg (fresh k a ha).2)
  exact (not_lt.mpr bound) (hN k ((le_max_left _ _).trans hk))

end AntPole.Connect
#print axioms AntPole.Connect.independent

namespace AntPole.Connect
variable {K α β γ : Type*} [Field K] [CharZero K]
  [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α]

/-- No preselected orders, normalized units, or minimal relation are required. -/
theorem independent_series (F : ℕ → Rat K)
    (g : γ → PowerSeries K) (hg : Function.Injective g)
    (hn : ∀ i, g i ≠ 0) (hz : ∀ i, constantCoeff (g i) = 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (o : β → ℕ) (hb : Function.Injective o)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, (g i).order.toNat = (g j).order.toNat →
      (coeff (g i).order.toNat (g i))^h = (coeff (g j).order.toNat (g j))^h →
      coeff (g i).order.toNat (g i) = coeff (g j).order.toNat (g j))
    (E : ℕ → Finset K) (fresh : ∀ k, ∀ a ∈ E k, New F (offset+h*k) a)
    (growth : ∀ M : ℕ, ∃ N, ∀ k ≥ N, M < (E k).card) :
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

end AntPole.Connect
#print axioms AntPole.Connect.independent_series

