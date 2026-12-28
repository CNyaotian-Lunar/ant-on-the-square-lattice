import SectionSeries
import Mathlib.Algebra.MvPolynomial.Variables

open MvPolynomial Truncation
noncomputable section
namespace Minimal
variable {R S ι : Type*} [CommRing R] [CommRing S] [DecidableEq ι]

def diff (i : ι) (p : MvPolynomial ι R) :=
  derivAt X i (map C p)

lemma value (f : R →+* S) (v : ι → S) (i : ι) (p : MvPolynomial ι R) :
    eval v (map f (diff i p)) = derivAt v i (map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [diff, derivAt, line]
  | add p q hp hq =>
    unfold diff at *
    simp only [map_add, derivAt, Polynomial.coeff_add] at *
    rw [hp,hq]
  | mul_X p j hp =>
    unfold diff at *
    rw [map_mul, map_X, product, map_mul, map_X, product]
    have e : eval X (map C p) = p := by simp
    rw [e, map_add, map_mul, map_X, map_add, map_mul, eval_X, hp]
    split <;> simp

lemma euler (i : ι) (p : MvPolynomial ι R) (m : ι →₀ ℕ) :
    coeff m (diff i p * X i) = coeff m p * (m i : R) := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    by_cases h : m = 0
    · subst m
      simp [diff, derivAt, line]
    · simp [diff, derivAt, line, coeff_C, Ne.symm h]
  | add p q hp hq =>
    unfold diff at *
    simp only [map_add, derivAt, Polynomial.coeff_add, add_mul, coeff_add] at *
    rw [hp,hq]
  | mul_X p j hp =>
    have e : eval X (map C p) = p := by simp
    have t : diff i (p * X j) * X i =
        (diff i p * X i) * X j + if i = j then p * X j else 0 := by
      unfold diff
      rw [map_mul, map_X, product, e, add_mul, mul_right_comm]
      split <;> simp_all
    rw [t, coeff_add]
    by_cases h : j ∈ m.support
    · obtain ⟨n,rfl⟩ : ∃ n, m = n + Finsupp.single j 1 :=
        ⟨_, (Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp h)).symm⟩
      rw [coeff_mul_X, hp, coeff_mul_X, Finsupp.add_apply]
      by_cases eq : i = j
      · subst j
        simp [mul_add]
      · simp [eq, Finsupp.single_eq_of_ne eq]
    · rw [coeff_mul_X', if_neg h]
      split <;> simp [coeff_mul_X',h]


lemma nonzero [IsDomain R] [CharZero R] (i : ι) (p : MvPolynomial ι R)
    (hi : i ∈ p.vars) : diff i p ≠ 0 := by
  obtain ⟨m,hm,h⟩ := (mem_vars i).mp hi
  have aux := euler i p m
  intro hz
  rw [hz, zero_mul, coeff_zero] at aux
  exact (mul_ne_zero (mem_support_iff.mp hm)
    (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp h))) aux.symm

lemma lowers (i : ι) (p : MvPolynomial ι R) (hne : diff i p ≠ 0) :
    (diff i p).totalDegree < p.totalDegree := by
  have h : (diff i p).support.Nonempty := by
    by_contra he
    apply hne
    apply eq_zero_iff.mpr
    intro m
    by_contra hm
    exact he ⟨m,mem_support_iff.mpr hm⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ (fun m : ι →₀ ℕ => m.sum fun _ e => e) h
  have hle : (diff i p).totalDegree ≤ m.sum (fun _ e => e) := Finset.sup_le hmax
  have hu : m + Finsupp.single i 1 ∈ p.support := by
    have ha := euler i p (m + Finsupp.single i 1)
    rw [coeff_mul_X] at ha
    apply mem_support_iff.mpr
    intro hz
    rw [hz, zero_mul] at ha
    exact mem_support_iff.mp hm ha
  have hl := le_totalDegree hu
  rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)] at hl
  exact lt_of_le_of_lt hle hl

omit [DecidableEq ι] in
lemma used (f : R →+* S) (hf : Function.Injective f) (v : ι → S)
    (p : MvPolynomial ι R) (hp : p ≠ 0) (hz : eval v (map f p) = 0) :
    p.vars.Nonempty := by
  by_contra he
  have hc : p.totalDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro m hm
    have hm0 : m = 0 := by
      ext j
      by_contra hj
      exact he ⟨j, (mem_vars _).mpr ⟨m,hm,Finsupp.mem_support_iff.mpr hj⟩⟩
    simp [hm0]
  have eq := totalDegree_eq_zero_iff_eq_C.mp hc
  rw [eq,map_C,eval_C] at hz
  have hzero : coeff 0 p = 0 := hf (by rw [hz,map_zero])
  exact hp (eq.trans (by rw [hzero,map_zero]))

theorem choose [IsDomain R] [CharZero R] (f : R →+* S) (hf : Function.Injective f)
    (v : ι → S) (rel : ∃ p : MvPolynomial ι R, p ≠ 0 ∧ eval v (map f p) = 0) :
    ∃ p : MvPolynomial ι R, p ≠ 0 ∧ eval v (map f p) = 0 ∧ p.vars.Nonempty ∧
    (∀ q : MvPolynomial ι R, q ≠ 0 → eval v (map f q) = 0 → p.totalDegree ≤ q.totalDegree) ∧
    (∀ i ∈ p.vars, derivAt v i (map f p) ≠ 0) := by
  classical
  obtain ⟨q,hq,hz⟩ := rel
  have h : ∃ n : ℕ, ∃ p : MvPolynomial ι R, p ≠ 0 ∧ eval v (map f p) = 0 ∧ p.totalDegree = n :=
    ⟨_,q,hq,hz,rfl⟩
  obtain ⟨p,hp,he,hd⟩ := Nat.find_spec h
  have hm : ∀ t : MvPolynomial ι R, t ≠ 0 → eval v (map f t) = 0 → p.totalDegree ≤ t.totalDegree :=
    fun t ht et => hd.trans_le (Nat.find_min' h ⟨t,ht,et,rfl⟩)
  refine ⟨p,hp,he,used f hf v p hp he,hm,?_⟩
  intro i hi ho
  have hn := nonzero i p hi
  exact (not_le.mpr (lowers i p hn)) (hm _ hn ((value f v i p).trans ho))

end Minimal
#print axioms Minimal.choose

namespace Minimal
open PowerSeries SectionSeries
variable {L β γ α : Type*} [Field L] [CharZero L]
  [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α]

def rotateOrder (m : γ → ℕ) (d : ℕ) (i : γ) :=
  if d ≤ m i then m i - d else Finset.univ.sup m + 1 + m i

def residual (m : γ → ℕ) (u : γ → PowerSeries L) (d : ℕ) (i : γ) :=
  PowerSeries.X ^ rotateOrder m d i * u i

omit [CharZero L] [DecidableEq γ] in
lemma shift_inj (m : γ → ℕ) (u : γ → PowerSeries L) (d : ℕ)
    (hc : ∀ i, PowerSeries.constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => PowerSeries.X ^ m i * u i)) :
    Function.Injective (residual m u d) := by
  have h0 (i : γ) : (u i).order = (0 : ℕ) := by
    rw [PowerSeries.order_eq_nat, coeff_zero_eq_constantCoeff]
    exact ⟨hc i, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  intro i j e
  unfold residual at e
  have ha := congrArg PowerSeries.order e
  rw [order_mul, order_mul, order_X_pow, order_X_pow, h0, h0, Nat.cast_zero,
    add_zero, add_zero] at ha
  have he : rotateOrder m d i = rotateOrder m d j := Nat.cast_injective ha
  rw [he] at e
  have hu := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) e
  have mi : m i ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ _)
  have mj : m j ≤ Finset.univ.sup m := Finset.le_sup (f := m) (Finset.mem_univ _)
  have mm : m i = m j := by
    unfold rotateOrder at he
    split_ifs at he <;> omega
  apply hg
  dsimp only
  rw [hu,mm]

omit [CharZero L] [DecidableEq γ] in
lemma shift_eq (m : γ → ℕ) (u : γ → PowerSeries L) (d : ℕ) (i : γ) (h : d ≤ m i) :
    PowerSeries.X ^ d * residual m u d i = PowerSeries.X ^ m i * u i := by
  rw [residual,rotateOrder,if_pos h,← mul_assoc,← pow_add,Nat.add_sub_of_le h]

omit [CharZero L] [DecidableEq γ] in
lemma shift_low (m : γ → ℕ) (u : γ → PowerSeries L) (d : ℕ) (i : γ) (h : m i = d) :
    residual m u d i = u i := by
  simp [residual,rotateOrder,h]

omit [CharZero L] [DecidableEq γ] in
lemma shift_high (m : γ → ℕ) (u : γ → PowerSeries L) (d : ℕ) (i : γ) (h : m i ≠ d) :
    PowerSeries.X ∣ residual m u d i := by
  have e : 0 < rotateOrder m d i := by unfold rotateOrder; split <;> omega
  exact dvd_mul_of_dvd_left (dvd_pow_self PowerSeries.X e.ne') _

variable {ι : Type*} [DecidableEq ι] {S : Type*} [CommRing S]

lemma unchanged (p : MvPolynomial ι S) (v w : ι → S) (he : ∀ i ∈ p.vars, v i = w i) :
    (eval v p = eval w p) ∧ ∀ i, derivAt v i p = derivAt w i p := by
  constructor
  · exact eval₂Hom_congr' (f₁ := RingHom.id S) rfl (fun i h _ => he i h) rfl
  · intro i
    have h : line v i p = line w i p := by
      unfold line
      exact eval₂Hom_congr' rfl (fun j hj _ => by rw [he j hj]) rfl
    rw [derivAt,derivAt,h]

def cut (g : γ → PowerSeries L) (ord : α → ℕ) (H : β → ℕ → L)
    (n : ℕ) (j : β × γ × α) : PowerSeries L :=
  ∑ l ∈ Finset.range n, PowerSeries.C ((l : L)^ord j.2.2 * H j.1 l) * (g j.2.1)^l

def family (g : γ → PowerSeries L) (ord : α → ℕ) (H : β → ℕ → L)
    (j : β × γ × α) : PowerSeries L :=
  PowerSeries.mk fun k => PowerSeries.coeff k (cut g ord H (k+1) j)

def weights (u : γ → PowerSeries L) (ord : α → ℕ) (H : β → ℕ → L) :=
  weighted (fun j : γ × α => u j.1) (fun j => ord j.2) H

omit [CharZero L] [Fintype β] [Fintype α] in
lemma actual (m : γ → ℕ) (u : γ → PowerSeries L) (ord : α → ℕ) (H : β → ℕ → L)
    (d : ℕ) (p : MvPolynomial (β × γ × α) (PowerSeries L))
    (h : ∀ j ∈ p.vars, d ≤ m j.2.1) :
    let g := fun i => PowerSeries.X ^ m i * u i
    let w := weights (residual m u d) ord H
    let v := family g ord H
    (eval (full d w) p = eval v p) ∧
    (∀ j, derivAt (full d w) j p = derivAt v j p) ∧
    (∀ n, eval (sectionSum PowerSeries.X d w n) p = eval (cut g ord H n) p) := by
  intro g w v
  have eq (n : ℕ) (j : β × γ × α) (hj : j ∈ p.vars) :
      sectionSum PowerSeries.X d w n j = cut g ord H n j := by
    rcases j with ⟨b,i,a⟩
    unfold w weights
    rw [original]
    simp only [cut,g,shift_eq m u d i (h _ hj)]
  have allv : ∀ j ∈ p.vars, full d w j = v j := by
    intro j hj
    ext k
    rw [full, PowerSeries.coeff_mk,eq _ _ hj]
    simp [v,family]
  obtain ⟨a,b⟩ := unchanged p _ _ allv
  exact ⟨a,b,fun n => (unchanged p _ _ (eq n)).1⟩

def grouped (m : γ → ℕ) (u : γ → PowerSeries L) (ord : α → ℕ) (d : ℕ)
    (v : β × γ × α → PowerSeries L) (p : MvPolynomial (β × γ × α) (PowerSeries L))
    (b : β) (n : ℕ) :=
  ∑ j ∈ (Finset.univ.filter (fun i => m i = d)) ×ˢ Finset.univ,
    groupTerm (fun j : γ × α => u j.1) (fun j => ord j.2) v p b n j

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

set_option maxHeartbeats 900000 in
theorem from_relation (f : R →+* PowerSeries L) (hf : Function.Injective f)
    (m : γ → ℕ) (hm : ∀ i, 0 < m i) (u : γ → PowerSeries L)
    (hc : ∀ i, PowerSeries.constantCoeff (u i) ≠ 0)
    (hg : Function.Injective (fun i => PowerSeries.X ^ m i * u i))
    (ord : α → ℕ) (ho : Function.Injective ord) (orderB : β → ℕ)
    (H : β → ℕ → L) (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i j, m i = m j →
      (PowerSeries.constantCoeff (u i))^h = (PowerSeries.constantCoeff (u j))^h →
      PowerSeries.constantCoeff (u i) = PowerSeries.constantCoeff (u j)) :
    let g := fun i => PowerSeries.X ^ m i * u i
    let v := family g ord H
    (∃ p : MvPolynomial (β × γ × α) R, p ≠ 0 ∧ eval v (map f p) = 0) →
    ∃ (p : MvPolynomial (β × γ × α) R) (d r : ℕ) (B : β),
      let q := map f p
      let M := grouped m u ord d v q
      p ≠ 0 ∧ eval v q = 0 ∧
      (∀ t : MvPolynomial (β × γ × α) R, t ≠ 0 → eval v (map f t) = 0 →
        p.totalDegree ≤ t.totalDegree) ∧
      (∀ j ∈ p.vars, derivAt v j q ≠ 0) ∧
      (∃ j ∈ p.vars, m j.2.1 = d) ∧ (∀ j ∈ p.vars, d ≤ m j.2.1) ∧
      (∀ n > r, PowerSeries.coeff (d*n+r) (eval (cut g ord H n) q) +
        ∑ b, H b n * PowerSeries.coeff r (M b n) = 0) ∧
      (∀ b, orderB B < orderB b → ∀ n > 0, PowerSeries.coeff r (M b n) = 0) ∧
      (∀ N : ℕ, ∃ k ≥ N, PowerSeries.coeff r (M B (offset + h*k)) ≠ 0) := by
  classical
  intro g v rel
  obtain ⟨p,hp,hz,hne,hmin,hdiff⟩ := choose f hf v rel
  obtain ⟨⟨b,i,a⟩,hi,hlo⟩ := Finset.exists_min_image p.vars (fun j => m j.2.1) hne
  let d := m i
  let q := map f p
  let I := Finset.univ.filter (fun j => m j = d)
  let t := residual m u d
  let V := full d (weights t ord H)
  have leq : ∀ j ∈ q.vars, d ≤ m j.2.1 := fun j hj => hlo j (vars_map p f hj)
  obtain ⟨hv,ha,ht⟩ := actual m u ord H d q leq
  have low (j) (hj : j ∈ I) : t j = u j :=
    shift_low _ _ _ _ (Finset.mem_filter.mp hj).2
  have hn (j) : t j ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero)
    intro e
    exact hc j (by rw [e,map_zero])
  have high (j) (hj : j ∉ I) : PowerSeries.X ∣ t j :=
    shift_high _ _ _ _ (fun he => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
  have hl (j) (hj : j ∈ I) : PowerSeries.constantCoeff (t j) ≠ 0 := by
    rw [low j hj]; exact hc j
  have nr (j) (hj : j ∈ I) (k) (hk : k ∈ I) :
      (PowerSeries.constantCoeff (t j))^h = (PowerSeries.constantCoeff (t k))^h →
      PowerSeries.constantCoeff (t j) = PowerSeries.constantCoeff (t k) := by
    rw [low j hj,low k hk]
    exact nonres j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  have present : derivAt V (b,i,a) q ≠ 0 := (ha _).trans_ne (hdiff _ hi)
  obtain ⟨r,B,he,hu,hs⟩ := section_witness t (shift_inj m u d hc hg) hn ord ho orderB H q d
    (hm i) I high hl h offset hh nr (hv.trans hz)
    ⟨b,i,a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,present⟩
  have eq : (fun b n => ∑ j ∈ I ×ˢ Finset.univ,
      groupTerm (fun j : γ × α => t j.1) (fun j => ord j.2) V q b n j) =
      grouped m u ord d v q := by
    funext b n
    apply Finset.sum_congr rfl
    intro j hj
    unfold groupTerm
    change derivAt V (b,j) q * (_ * (t j.1)^n) = _
    rw [show derivAt V (b,j) q = derivAt v (b,j) q from ha _,low _ (Finset.mem_product.mp hj).1]
  refine ⟨p,d,r,B,hp,hz,hmin,hdiff,⟨_,hi,rfl⟩,hlo,?_,?_,?_⟩
  · intro n hn'
    rw [← ht n,← eq]
    exact he n hn'
  · rw [← eq]; exact hu
  · rw [← eq]; exact hs

end Minimal
#print axioms Minimal.from_relation

