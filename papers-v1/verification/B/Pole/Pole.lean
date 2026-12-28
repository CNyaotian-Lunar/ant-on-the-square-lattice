import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Derivative
noncomputable section
open Polynomial
namespace AntPole
variable {K : Type*} [Field K]
abbrev Rat (K : Type*) [Field K] := FractionRing K[X]
abbrev ι := algebraMap K[X] (Rat K)

lemma inj : Function.Injective (ι (K := K)) := IsFractionRing.injective _ _
lemma nz {q : K[X]} (h : q ≠ 0) : ι q ≠ 0 := (map_ne_zero_iff ι inj).mpr h
lemma ne {a : K} {q : K[X]} (h : q.eval a ≠ 0) : q ≠ 0 := by
  rintro rfl
  exact h (eval_zero)

lemma rep (f : Rat K) : ∃ p q : K[X], q ≠ 0 ∧ f * ι q = ι p := by
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (A := K[X]) f
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hq
  exact ⟨p,q,hn,((div_eq_iff (nz hn)).mp h).symm⟩

def Rule (f g : Rat K) := ∀ p q : K[X], f * ι q = ι p →
  g * ι q = ι (derivative p) - f * ι (derivative q)

theorem existsD (f : Rat K) : ∃ g, Rule f g := by
  obtain ⟨u,v,hv,he⟩ := rep f
  refine ⟨(ι (derivative u) - f * ι (derivative v)) / ι v, ?_⟩
  intro p q h
  have hh : u*q = p*v := by
    apply inj
    rw [map_mul,map_mul,← h,← he]
    ring
  have h' := congrArg (fun t => ι (derivative t)) hh
  simp only [derivative_mul, map_add, map_mul] at h'
  rw [← he,← h] at h'
  rw [div_mul_eq_mul_div, div_eq_iff (nz hv)]
  linear_combination h'

def D (f : Rat K) : Rat K := Classical.choose (existsD f)
lemma rule (f : Rat K) : Rule f (D f) := Classical.choose_spec (existsD f)

def Reg (a : K) (f : Rat K) := ∃ p q : K[X], q.eval a ≠ 0 ∧ f * ι q = ι p
def Pole (a : K) (m : ℕ) (f : Rat K) := 0 < m ∧ ∃ p q : K[X],
  p.eval a ≠ 0 ∧ q.eval a ≠ 0 ∧ f * ι ((X-C a)^m * q) = ι p

lemma factor (a : K) {q : K[X]} (hq : q ≠ 0) :
    ∃ v : K[X], v.eval a ≠ 0 ∧ q = (X-C a)^q.rootMultiplicity a * v := by
  obtain ⟨v,hv,hn⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq a
  exact ⟨v,fun h => hn (dvd_iff_isRoot.mpr h),hv⟩

theorem poleOfNotReg {a : K} {f : Rat K} (h : ¬Reg a f) : ∃ m, Pole a m f := by
  obtain ⟨p,q,hq,he⟩ := rep f
  have hp : p ≠ 0 := by
    intro h0
    rw [h0,map_zero] at he
    have hf := (mul_eq_zero.mp he).resolve_right (nz hq)
    exact h ⟨0,1,by simp,by simp [hf]⟩
  obtain ⟨v,hv,hq'⟩ := factor a hq
  obtain ⟨u,hu,hp'⟩ := factor a hp
  generalize q.rootMultiplicity a = n at hq'
  generalize p.rootMultiplicity a = m at hp'
  rw [hq',hp'] at he
  rcases lt_or_ge m n with hl|hl
  · refine ⟨n-m,Nat.sub_pos_of_lt hl,u,v,hu,hv,?_⟩
    apply mul_left_cancel₀ (nz (pow_ne_zero m (X_sub_C_ne_zero a)))
    rw [← map_mul,← he,mul_left_comm,← map_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le hl.le]
  · exfalso
    apply h
    refine ⟨(X-C a)^(m-n)*u,v,hv,?_⟩
    apply mul_left_cancel₀ (nz (pow_ne_zero n (X_sub_C_ne_zero a)))
    rw [mul_left_comm,← map_mul,← map_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le hl]
    exact he

variable {a : K} {f g : Rat K} {m : ℕ}

lemma Reg.poly (a : K) (p : K[X]) : Reg a (ι p) :=
  ⟨p,1,by simp,by simp⟩

lemma Reg.add (h : Reg a f) (k : Reg a g) : Reg a (f+g) := by
  obtain ⟨p,q,hq,he⟩ := h
  obtain ⟨u,v,hv,hf⟩ := k
  refine ⟨p*v+u*q,q*v,by simp [hq,hv],?_⟩
  simp only [map_add,map_mul,← he,← hf]
  ring

lemma Reg.neg (h : Reg a f) : Reg a (-f) := by
  obtain ⟨p,q,hq,he⟩ := h
  exact ⟨-p,q,hq,by rw [neg_mul,he,map_neg]⟩

lemma Reg.mul (h : Reg a f) (k : Reg a g) : Reg a (f*g) := by
  obtain ⟨p,q,hq,he⟩ := h
  obtain ⟨u,v,hv,hf⟩ := k
  refine ⟨p*u,q*v,by simp [hq,hv],?_⟩
  simp only [map_mul,← he,← hf]
  ring

lemma Reg.sum {s : Finset ℕ} {F : ℕ → Rat K} (h : ∀ i ∈ s, Reg a (F i)) :
    Reg a (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using poly a (0:K[X])
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma Reg.diff (h : Reg a f) : Reg a (D f) := by
  obtain ⟨p,q,hq,he⟩ := h
  refine ⟨derivative p*q-p*derivative q,q*q,by simp [hq],?_⟩
  rw [map_mul,← mul_assoc,rule f _ _ he,map_sub,map_mul,map_mul,← he]
  ring

lemma Pole.scale (h : Pole a m f) {n : ℕ} (hn : m ≤ n) :
    Reg a (f * ι ((X-C a)^n)) := by
  obtain ⟨_,p,q,_,hq,he⟩ := h
  refine ⟨p*(X-C a)^(n-m),q,hq,?_⟩
  rw [map_mul,← he,map_mul, map_pow,map_pow,map_pow]
  nth_rw 1 [← Nat.add_sub_of_le hn]
  rw [pow_add]
  ring

lemma Pole.diff [CharZero K] (h : Pole a m f) : Pole a (m+1) (D f) := by
  obtain ⟨hm,p,q,hp,hq,he⟩ := h
  refine ⟨by omega,(derivative p*q-p*derivative q)*(X-C a)-p*q*C (m:K),q*q,?_,by simp [hq],?_⟩
  · simp [hp,hq,hm.ne']
  have hd := rule f _ _ he
  cases m with
  | zero => omega
  | succ k =>
    rw [derivative_mul,derivative_X_sub_C_pow,Nat.add_sub_cancel] at hd
    simp only [
      map_add,map_mul,map_pow,pow_succ] at hd
    simp only [map_mul,map_pow,pow_succ] at he
    rw [map_sub,map_mul ι (_ - _) (X-C a),map_sub]
    simp only [map_mul,map_pow,pow_succ]
    linear_combination (ι (X-C a) * ι q) * hd -
      (ι q * ι (C (↑(k+1):K)) + ι (derivative q) * ι (X-C a)) * he

lemma Pole.iter [CharZero K] (h : Pole a m f) (b : ℕ) :
    Pole a (m+b) (D^[b] f) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact ih.diff


lemma Pole.force (h : Pole a (m+1) f) {P : K[X]}
    (hr : Reg a (ι P * f * ι ((X-C a)^m))) : P.eval a = 0 := by
  obtain ⟨_,p,q,hp,hq,he⟩ := h
  obtain ⟨u,v,hv,hf⟩ := hr
  have hpoly : P*p*v = u*(X-C a)*q := by
    apply inj
    rw [map_mul,map_mul,map_mul,map_mul,← he,← hf,map_mul,map_pow,map_pow,pow_succ]
    ring
  have hh := congrArg (eval a) hpoly
  simpa [hp,hv] using hh

theorem highest [CharZero K] (hf : ¬Reg a f) (P : ℕ → K[X]) (B : ℕ)
    (hr : Reg a (∑ b ∈ Finset.range (B+1), ι (P b) * D^[b] f)) :
    (P B).eval a = 0 := by
  obtain ⟨m,h⟩ := poleOfNotReg hf
  have hm := h.1
  let n := m+B-1
  have hn : m+B = n+1 := by omega
  have ht := h.iter B
  rw [hn] at ht
  apply ht.force
  have hh := hr.mul (Reg.poly a ((X-C a)^n))
  rw [Finset.sum_range_succ,add_mul,Finset.sum_mul] at hh
  have hlow : Reg a (∑ b ∈ Finset.range B, ι (P b) * D^[b] f * ι ((X-C a)^n)) := by
    apply Reg.sum
    intro b hb
    rw [mul_assoc]
    have := Finset.mem_range.mp hb
    exact (Reg.poly a _).mul ((h.iter b).scale (by omega))
  simpa using hlow.neg.add hh


theorem count [CharZero K] (E : Finset K) (c : ℕ → Rat K) (P : ℕ → K[X])
    (B : ℕ) {q : K[X]} (hq : q ≠ 0)
    (hc : ∀ b ≤ B, ι q * c b = ι (P b)) (hn : c B ≠ 0)
    (hp : ∀ a ∈ E, ¬Reg a f)
    (hr : ∀ a ∈ E, Reg a (∑ b ∈ Finset.range (B+1), c b * D^[b] f)) :
    E.card ≤ (P B).natDegree := by
  have hne : P B ≠ 0 := by
    intro hz
    have h := hc B le_rfl
    rw [hz,map_zero] at h
    exact mul_ne_zero (nz hq) hn h
  apply card_le_degree_of_subset_roots (p := P B)
  intro a ha
  rw [mem_roots hne]
  apply highest (hp a ha) P B
  have h := (Reg.poly a q).mul (hr a ha)
  rw [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [← mul_assoc,hc b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))]

#check highest
#check count
#print axioms count
#print axioms Reg.diff

variable {I : Type*} [Fintype I]

lemma common (Z : I → Rat K) : ∃ q : K[X], q ≠ 0 ∧
    ∃ P : I → K[X], ∀ i, ι q * Z i = ι (P i) := by
  classical
  choose p q hq he using fun i => rep (Z i)
  refine ⟨∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ => hq i),
    fun i => p i * ∏ j ∈ Finset.univ.erase i, q j,?_⟩
  intro i
  dsimp only
  rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i),map_mul,map_mul,← he]
  ring

def Comb (Z : I → Rat K) (w : I → K) := ∑ i, ι (C (w i)) * Z i

theorem uniform [CharZero K] (Z : I → Rat K) :
    ∃ M : ℕ, ∀ (E : Finset K) (F : Rat K) (c : ℕ → Rat K) (B : ℕ),
      (∀ b ≤ B, ∃ w, c b = Comb Z w) → c B ≠ 0 →
      (∀ a ∈ E, ¬Reg a F) →
      (∀ a ∈ E, Reg a (∑ b ∈ Finset.range (B+1), c b * D^[b] F)) →
      E.card ≤ M := by
  classical
  obtain ⟨q,hq,P,he⟩ := common Z
  refine ⟨Finset.univ.sup (fun i => (P i).natDegree),?_⟩
  intro E F c B hc hn hp hr
  have hall : ∀ b, ∃ w, b ≤ B → c b = Comb Z w := by
    intro b
    by_cases hb : b ≤ B
    · obtain ⟨w,hw⟩ := hc b hb
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun hh => (hb hh).elim⟩
  choose w hw using hall
  let R := fun b => ∑ i, C (w b i) * P i
  have hm : ∀ b ≤ B, ι q * c b = ι (R b) := by
    intro b hb
    rw [hw b hb]
    unfold Comb R
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← he,mul_left_comm]
  refine (count E c R B hq hm hn hp hr).trans ?_
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (Finset.le_sup (f := fun j => (P j).natDegree) hi)

#check uniform
#print axioms uniform
end AntPole
