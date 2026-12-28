import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import DomainProgression
import Mathlib.Data.Nat.Choose.Cast
import Truncation

/-! Formal section sums and the exact coefficient identity behind the new-pole method. -/
noncomputable section
open PowerSeries Truncation
namespace SectionSeries
variable {K ι : Type*} [CommRing K]

def full (d : ℕ) (a : ι → ℕ → PowerSeries K) (i : ι) : PowerSeries K :=
  PowerSeries.mk fun k => coeff k (sectionSum X d a (k+1) i)

lemma stable (d : ℕ) (a : ι → ℕ → PowerSeries K) (i : ι) (k m M : ℕ)
    (hm : k < d*m) (hle : m ≤ M) :
    coeff k (sectionSum X d a m i) = coeff k (sectionSum X d a M i) := by
  unfold sectionSum
  rw [map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono hle)
  intro l _ h
  have ml : m ≤ l := Nat.le_of_not_lt (mt Finset.mem_range.mpr h)
  have kl := lt_of_lt_of_le hm (Nat.mul_le_mul_left d ml)
  rw [coeff_X_pow_mul', if_neg (not_le_of_gt kl)]

theorem tail (d : ℕ) (hd : 0 < d) (a : ι → ℕ → PowerSeries K) (m : ℕ) (i : ι) :
    X^(d*m) ∣ full d a i - sectionSum X d a m i := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [map_sub, sub_eq_zero, full, coeff_mk]
  have hl : k < d*(k+1) := lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_mul_of_pos_left _ hd)
  exact (stable d a i k _ (max (k+1) m) hl (le_max_left _ _)).trans
    (stable d a i k _ _ hk (le_max_right _ _)).symm

variable [DecidableEq ι] [Fintype ι]

theorem extract (d n r : ℕ) (a : ι → ℕ → PowerSeries K)
    (p : MvPolynomial ι (PowerSeries K)) (hd : 0 < d) (hr : r < d*n)
    (rel : MvPolynomial.eval (full d a) p = 0)
    (combined : ∀ l > n, X^r ∣ block (full d a) p a l) :
    coeff (d*n+r) (MvPolynomial.eval (sectionSum X d a n) p) +
      coeff r (block (full d a) p a n) = 0 := by
  have h := isolate _ p X d n r a hd hr rel (tail d hd a) combined
  have hz := X_pow_dvd_iff.mp h (d*n+r) (Nat.lt_succ_self _)
  rw [map_add, coeff_X_pow_mul', if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hz
  exact hz


variable {β : Type*} [DecidableEq β] [Fintype β]

/-- i packages both substitution and order of the Euler derivative. -/
def weighted (u : ι → PowerSeries K) (ord : ι → ℕ) (H : β → ℕ → K)
    (j : β × ι) (l : ℕ) : PowerSeries K :=
  C (H j.1 l) * (C ((l : K)^ord j.2) * (u j.2)^l)

omit [DecidableEq ι] [Fintype ι] [DecidableEq β] [Fintype β] in
lemma original (u : ι → PowerSeries K) (ord : ι → ℕ) (H : β → ℕ → K)
    (b : β) (i : ι) (d n : ℕ) :
    sectionSum X d (weighted u ord H) n (b,i) =
      ∑ l ∈ Finset.range n, C ((l : K)^ord i * H b l) * (X^d * u i)^l := by
  unfold sectionSum
  apply Finset.sum_congr rfl
  intro l _
  simp only [weighted, map_mul, mul_pow, pow_mul]
  ring

def groupTerm (u : ι → PowerSeries K) (ord : ι → ℕ)
    (v : β × ι → PowerSeries K) (p : MvPolynomial (β × ι) (PowerSeries K))
    (b : β) (l : ℕ) (i : ι) :=
  derivAt v (b,i) p * (C ((l : K)^ord i) * (u i)^l)

lemma block_eq (u : ι → PowerSeries K) (ord : ι → ℕ) (H : β → ℕ → K)
    (v : β × ι → PowerSeries K) (p : MvPolynomial (β × ι) (PowerSeries K)) (l : ℕ) :
    block v p (weighted u ord H) l =
      ∑ b, C (H b l) * ∑ i, groupTerm u ord v p b l i := by
  unfold block
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [weighted, groupTerm]
  ring

omit [Fintype β] in
lemma only_low (u : ι → PowerSeries K) (ord : ι → ℕ)
    (v : β × ι → PowerSeries K) (p : MvPolynomial (β × ι) (PowerSeries K))
    (I : Finset ι) (high : ∀ i ∉ I, X ∣ u i)
    (b : β) (l k : ℕ) (hk : k < l) :
    coeff k (∑ i, groupTerm u ord v p b l i) =
      coeff k (∑ i ∈ I, groupTerm u ord v p b l i) := by
  rw [map_sum, map_sum]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hdiv : X^l ∣ groupTerm u ord v p b l i :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (high i hi) l) _) _
  exact X_pow_dvd_iff.mp hdiv k hk

theorem grouped_extract (u : ι → PowerSeries K) (ord : ι → ℕ) (H : β → ℕ → K)
    (p : MvPolynomial (β × ι) (PowerSeries K))
    (d n r : ℕ) (hd : 0 < d) (hr : r < n)
    (I : Finset ι) (high : ∀ i ∉ I, X ∣ u i)
    (rel : MvPolynomial.eval (full d (weighted u ord H)) p = 0)
    (least : ∀ b l, 0 < l → ∀ k < r,
      coeff k (∑ i ∈ I, groupTerm u ord (full d (weighted u ord H)) p b l i) = 0) :
    coeff (d*n+r) (MvPolynomial.eval (sectionSum X d (weighted u ord H) n) p) +
    ∑ b, H b n * coeff r
      (∑ i ∈ I, groupTerm u ord (full d (weighted u ord H)) p b n i) = 0 := by
  let v := full d (weighted u ord H)
  have hc : ∀ l > n, X^r ∣ block v p (weighted u ord H) l := by
    intro l hl
    rw [X_pow_dvd_iff, block_eq]
    intro k hk
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro b _
    rw [coeff_C_mul, only_low u ord v p I high b l k (by omega), least b l (by omega) k hk, mul_zero]
  have h := extract d n r _ p hd (hr.trans_le (Nat.le_mul_of_pos_left _ hd)) rel hc
  rw [block_eq, map_sum] at h
  simp only [coeff_C_mul, only_low u ord _ p I high _ n r hr] at h
  exact h


section Minimum
variable {γ α : Type*} [DecidableEq γ] [Fintype γ] [DecidableEq α] [Fintype α]
  [IsDomain K] [CharZero K]

omit [Fintype γ] in
/-- Nonzero evaluated partial in a minimal-order group gives a first y coefficient.
Distinctness is of whole series, not of constant terms. -/
theorem first_order
    (u : γ → PowerSeries K) (hu : Function.Injective u) (hn : ∀ i, u i ≠ 0)
    (ord : α → ℕ) (ho : Function.Injective ord)
    (v : β × γ × α → PowerSeries K) (p : MvPolynomial (β × γ × α) (PowerSeries K))
    (I : Finset γ)
    (present : ∃ b i a, i ∈ I ∧ derivAt v (b,i,a) p ≠ 0) :
    ∃ r : ℕ, (∃ b l, 0 < l ∧ coeff r (∑ j ∈ I ×ˢ Finset.univ,
      groupTerm (fun j : γ × α => u j.1) (fun j => ord j.2) v p b l j) ≠ 0) ∧
      (∀ b l, 0 < l → ∀ k < r, coeff k (∑ j ∈ I ×ˢ Finset.univ,
      groupTerm (fun j : γ × α => u j.1) (fun j => ord j.2) v p b l j) = 0) := by
  classical
  letI : CharZero (PowerSeries K) := ⟨fun m n h => Nat.cast_injective (R := K)
    (by simpa using congrArg (constantCoeff (R := K)) h)⟩
  let M := fun b l => ∑ j ∈ I ×ˢ Finset.univ,
    groupTerm (fun j : γ × α => u j.1) (fun j => ord j.2) v p b l j
  obtain ⟨b,i,a,hi,ha⟩ := present
  let Q := fun t => ∑ j, Polynomial.C (derivAt v (b,t,j) p) * Polynomial.X ^ ord j
  have hQ : Q i ≠ 0 := by
    intro hz
    have he := congrArg (fun q : Polynomial (PowerSeries K) => q.coeff (ord a)) hz
    simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, ho.eq_iff,
      Polynomial.coeff_zero] at he
    exact ha (by simpa using he)
  have hiu : Function.Injective (fun t => u t ^ (1:ℕ)) := by simpa using hu
  obtain ⟨k,_,hk⟩ := DomainProgression.unbounded_nonzero I u 1 1 (by decide)
    hn hiu Q ⟨i,hi,hQ⟩ 0
  let l := 1 + 1*k
  have hm : M b l ≠ 0 := by
    intro hz
    apply hk
    change ∑ t ∈ I, u t ^ l * (Q t).eval (l : PowerSeries K) = 0
    rw [← hz]
    unfold M
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro t _
    unfold Q
    rw [Polynomial.eval_finset_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [groupTerm, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_pow, map_natCast]
    ring
  let W := fun r => ∃ b' l', 0 < l' ∧ coeff r (M b' l') ≠ 0
  have hW : ∃ r, W r := by
    by_contra no
    apply hm
    apply (forall_coeff_eq_zero _).mp
    intro r
    by_contra ne
    exact no ⟨r,b,l,by unfold l; omega,ne⟩
  refine ⟨Nat.find hW, Nat.find_spec hW, ?_⟩
  intro b' l' hl t ht
  by_contra ne
  exact (Nat.find_min hW ht) ⟨b',l',hl,ne⟩

/-- One nonzero evaluated partial suffices. For all n past the selected coefficient,
the relation yields an exact identity isolating the nth original section. -/
theorem new_section
    (u : γ → PowerSeries K) (hu : Function.Injective u) (hn : ∀ i, u i ≠ 0)
    (ord : α → ℕ) (ho : Function.Injective ord)
    (H : β → ℕ → K) (p : MvPolynomial (β × γ × α) (PowerSeries K))
    (d : ℕ) (hd : 0 < d) (I : Finset γ) (high : ∀ i ∉ I, X ∣ u i) :
    let U := fun j : γ × α => u j.1
    let O := fun j : γ × α => ord j.2
    let w := weighted U O H
    let v := full d w
    let M := fun b l => ∑ j ∈ I ×ˢ Finset.univ, groupTerm U O v p b l j
    MvPolynomial.eval v p = 0 →
    (∃ b i a, i ∈ I ∧ derivAt v (b,i,a) p ≠ 0) →
    ∃ r : ℕ, (∃ b l, 0 < l ∧ coeff r (M b l) ≠ 0) ∧
      (∀ b l, 0 < l → ∀ k < r, coeff k (M b l) = 0) ∧
      ∀ n > r, coeff (d*n+r) (MvPolynomial.eval (sectionSum X d w n) p) +
        ∑ b, H b n * coeff r (M b n) = 0 := by
  intro U O w v M rel present
  obtain ⟨r,hr,least⟩ := first_order u hu hn ord ho v p I present
  refine ⟨r,hr,least,?_⟩
  intro n hnr
  apply grouped_extract U O H p d n r hd hnr (I ×ˢ Finset.univ) _ rel least
  intro j hj
  exact high j.1 (fun h => hj (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))

end Minimum

end SectionSeries

#print axioms SectionSeries.new_section
#print axioms SectionSeries.first_order
#print axioms SectionSeries.tail
#print axioms SectionSeries.extract
#print axioms SectionSeries.original
#print axioms SectionSeries.grouped_extract

namespace Exponential
variable {L : Type*} [Field L] [CharZero L]

def normalized (u : PowerSeries L) := C (constantCoeff u)⁻¹ * u - 1

def expansion (A u : PowerSeries L) (r : ℕ) : Polynomial L :=
  ∑ j ∈ Finset.range (r+1),
    Polynomial.C (coeff r (A * normalized u ^ j) / (j.factorial : L)) * descPochhammer L j

lemma stabilize (A w : PowerSeries L) (r n : ℕ) (hw : X ∣ w) :
    coeff r (A * (w+1)^n) =
      ∑ j ∈ Finset.range (r+1), coeff r (A*w^j) * (n.choose j : L) := by
  let f := fun j => coeff r (A*w^j) * (n.choose j : L)
  have he : coeff r (A*(w+1)^n) = ∑ j ∈ Finset.range (n+1), f j := by
    rw [add_pow, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
    unfold f
    rw [← mul_assoc, ← coeff_mul_C, map_natCast]
  rw [he]
  change _ = ∑ j ∈ Finset.range (r+1), f j
  rcases le_total n r with h | h
  · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j _ hj
    have lt : n < j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    simp [f, Nat.choose_eq_zero_of_lt lt]
  · symm
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
    intro j _ hj
    have lt : r < j := Nat.le_of_not_lt (mt Finset.mem_range.mpr hj)
    have hz : X^j ∣ A*w^j := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw j) _
    simp [f, X_pow_dvd_iff.mp hz r lt]

theorem binomial (A u : PowerSeries L) (r n : ℕ) (hu : constantCoeff u ≠ 0) :
    coeff r (A * u^n) = (constantCoeff u)^n * (expansion A u r).eval (n : L) := by
  have hw : X ∣ normalized u := by
    rw [X_dvd_iff]
    simp [normalized, hu]
  have he : C (constantCoeff u) * (normalized u + 1) = u := by
    rw [normalized, sub_add_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul]
  have hh : A * u^n = C ((constantCoeff u)^n) * (A*(normalized u+1)^n) := by
    calc
      _ = A*(C (constantCoeff u) * (normalized u + 1))^n := by rw [he]
      _ = _ := by rw [mul_pow, map_pow]; ring
  rw [hh, coeff_C_mul, stabilize A _ r n hw, expansion, Polynomial.eval_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Nat.cast_choose_eq_descPochhammer_div]
  ring

variable {ι : Type*}

def seqCoeff (s : Finset ι) (u A : ι → PowerSeries L) (ord : ι → ℕ) (r n : ℕ) :=
  coeff r (∑ i ∈ s, A i * (C ((n : L)^ord i) * u i ^ n))

/-- Group equal constant terms after coefficient extraction. -/
theorem represent [DecidableEq L] (s : Finset ι) (u A : ι → PowerSeries L)
    (ord : ι → ℕ) (r : ℕ) (hu : ∀ i ∈ s, constantCoeff (u i) ≠ 0) :
    ∃ Q : L → Polynomial L, ∀ n : ℕ, seqCoeff s u A ord r n =
      ∑ a ∈ s.image (fun i => constantCoeff (u i)), a^n * (Q a).eval (n : L) := by
  let g := fun i => constantCoeff (u i)
  let P := fun i => Polynomial.X ^ ord i * expansion (A i) (u i) r
  refine ⟨fun a => ∑ i ∈ s with g i = a, P i, ?_⟩
  intro n
  unfold seqCoeff
  rw [map_sum, ← Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image g) (g := g) (fun _ h => Finset.mem_image_of_mem _ h)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hs,hg⟩ := Finset.mem_filter.mp hi
  rw [mul_left_comm, coeff_C_mul, binomial _ _ _ _ (hu i hs), ← hg]
  simp only [P, g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

theorem survives (s : Finset ι) (u A : ι → PowerSeries L)
    (ord : ι → ℕ) (r h offset : ℕ) (hh : 0 < h)
    (hu : ∀ i ∈ s, constantCoeff (u i) ≠ 0)
    (nonres : ∀ i ∈ s, ∀ j ∈ s, (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j))
    (nz : ∃ m, seqCoeff s u A ord r m ≠ 0) (N : ℕ) :
    ∃ k ≥ N, seqCoeff s u A ord r (offset + h*k) ≠ 0 := by
  classical
  let g := fun i => constantCoeff (u i)
  let T := s.image g
  obtain ⟨Q, hQ⟩ := represent s u A ord r hu
  let a : T → L := fun t => t.val
  have ha : ∀ t, a t ≠ 0 := by
    rintro ⟨t,ht⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact hu _ hi
  have hin : Function.Injective (fun t => (a t)^h) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact Subtype.ext (nonres i hi j hj e)
  have rep (n : ℕ) : seqCoeff s u A ord r n =
      ∑ t ∈ T.attach, a t ^ n * (Q (a t)).eval (n : L) := by
    rw [hQ]
    exact (Finset.sum_attach T (fun x => x ^ n * (Q x).eval (n : L))).symm
  have hne : ∃ t ∈ T.attach, Q (a t) ≠ 0 := by
    obtain ⟨m,hm⟩ := nz
    by_contra bad
    apply hm
    rw [rep]
    apply Finset.sum_eq_zero
    intro t ht
    have hz : Q (a t) = 0 := by
      by_contra h
      exact bad ⟨t,ht,h⟩
    rw [hz, Polynomial.eval_zero, mul_zero]
  obtain ⟨k,hk,he⟩ := DomainProgression.unbounded_nonzero T.attach a h offset hh
    ha hin (fun t => Q (a t)) hne N
  exact ⟨k,hk,by rw [rep]; exact he⟩

end Exponential
#print axioms Exponential.binomial
#print axioms Exponential.represent
#print axioms Exponential.survives

namespace SectionSeries
variable {L β γ α : Type*} [Field L] [CharZero L]
  [DecidableEq β] [Fintype β] [DecidableEq γ] [Fintype γ]
  [DecidableEq α] [Fintype α]

/-- A highest effective order with coefficients surviving every tail of the progression.
The hypotheses concern a polynomial relation and one of its evaluated partials. -/
theorem section_witness
    (u : γ → PowerSeries L) (hu : Function.Injective u) (hn : ∀ i, u i ≠ 0)
    (ord : α → ℕ) (ho : Function.Injective ord) (orderB : β → ℕ)
    (H : β → ℕ → L) (p : MvPolynomial (β × γ × α) (PowerSeries L))
    (d : ℕ) (hd : 0 < d) (I : Finset γ) (high : ∀ i ∉ I, X ∣ u i)
    (low : ∀ i ∈ I, constantCoeff (u i) ≠ 0)
    (h offset : ℕ) (hh : 0 < h)
    (nonres : ∀ i ∈ I, ∀ j ∈ I, (constantCoeff (u i))^h = (constantCoeff (u j))^h →
      constantCoeff (u i) = constantCoeff (u j)) :
    let U := fun j : γ × α => u j.1
    let O := fun j : γ × α => ord j.2
    let w := weighted U O H
    let v := full d w
    let M := fun b l => ∑ j ∈ I ×ˢ Finset.univ, groupTerm U O v p b l j
    MvPolynomial.eval v p = 0 →
    (∃ b i a, i ∈ I ∧ derivAt v (b,i,a) p ≠ 0) →
    ∃ (r : ℕ) (B : β),
      (∀ n > r, coeff (d*n+r) (MvPolynomial.eval (sectionSum X d w n) p) +
        ∑ b, H b n * coeff r (M b n) = 0) ∧
      (∀ b, orderB B < orderB b → ∀ n > 0, coeff r (M b n) = 0) ∧
      (∀ N : ℕ, ∃ k ≥ N, coeff r (M B (offset + h*k)) ≠ 0) := by
  classical
  intro U O w v M rel present
  obtain ⟨r,⟨b,l,hl,he⟩,_,extractEq⟩ :=
    new_section u hu hn ord ho H p d hd I high rel present
  let S := Finset.univ.filter (fun t => ∃ m, 0 < m ∧ coeff r (M t m) ≠ 0)
  have hs : S.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hl, he⟩⟩
  obtain ⟨B,hB,maxB⟩ := Finset.exists_max_image S orderB hs
  refine ⟨r,B,extractEq,?_,?_⟩
  · intro t lt m hm
    by_contra ne
    exact (not_le_of_gt lt) (maxB t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,hm,ne⟩))
  · obtain ⟨m,_,hm⟩ := (Finset.mem_filter.mp hB).2
    intro N
    exact Exponential.survives (I ×ˢ Finset.univ) U (fun j => derivAt v (B,j) p)
      O r h offset hh (fun i hi => low _ (Finset.mem_product.mp hi).1)
      (fun i hi j hj => nonres _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hj).1)
      ⟨m,hm⟩ N

end SectionSeries
#check SectionSeries.section_witness
#print axioms SectionSeries.section_witness


