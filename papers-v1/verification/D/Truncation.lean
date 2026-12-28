import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

noncomputable section
open MvPolynomial
namespace Truncation
variable {R ι : Type*} [CommRing R] [DecidableEq ι]

/-- Evaluate on the i-th coordinate line through x with indeterminate displacement. -/
def line (x : ι → R) (i : ι) : MvPolynomial ι R →+* Polynomial R :=
  eval₂Hom Polynomial.C (fun j => Polynomial.C (x j) + if i = j then Polynomial.X else 0)

def derivAt (x : ι → R) (i : ι) (p : MvPolynomial ι R) : R :=
  (line x i p).coeff 1

lemma constant (x : ι → R) (i : ι) (p : MvPolynomial ι R) :
    (line x i p).coeff 0 = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [line]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]
  | mul_X p j hp =>
    have e : line x i (X j) = Polynomial.C (x j) + if i = j then Polynomial.X else 0 :=
      eval₂Hom_X' _ _ _
    rw [map_mul, e, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, hp,
      map_mul, eval_X]
    split <;> simp

lemma product (x : ι → R) (i j : ι) (p : MvPolynomial ι R) :
    derivAt x i (p * X j) =
      derivAt x i p * x j + if i = j then eval x p else 0 := by
  have e : line x i (X j) = Polynomial.C (x j) + if i = j then Polynomial.X else 0 :=
    eval₂Hom_X' _ _ _
  unfold derivAt
  rw [map_mul, e, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
  split
  · rw [Polynomial.coeff_mul_X, constant]
  · simp

variable [Fintype ι]

def lin (x y : ι → R) (p : MvPolynomial ι R) :=
  ∑ i, derivAt x i p * (x i - y i)

lemma lin_add (x y : ι → R) (p q : MvPolynomial ι R) :
    lin x y (p+q) = lin x y p + lin x y q := by
  simp only [lin, derivAt, map_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

lemma lin_mul (x y : ι → R) (p : MvPolynomial ι R) (j : ι) :
    lin x y (p * X j) = lin x y p * x j + eval x p * (x j - y j) := by
  simp only [lin, product, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem linearize (x y : ι → R) (t : R) (hd : ∀ i, t ∣ x i - y i)
    (p : MvPolynomial ι R) : t^2 ∣ eval y p - eval x p + lin x y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lin, derivAt, line]
  | add p q hp hq =>
    rw [map_add, map_add, lin_add]
    convert dvd_add hp hq using 1
    ring
  | mul_X p j hp =>
    have hlin : t ∣ lin x y p := Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (hd i) _)
    have h2 : t^2 ∣ (x j - y j) * lin x y p := by
      rw [pow_two]
      exact mul_dvd_mul (hd j) hlin
    rw [map_mul, map_mul, eval_X, eval_X, lin_mul]
    convert dvd_add (dvd_mul_of_dvd_left hp (y j)) h2 using 1
    ring


/-- An original-index truncation, after taking out the common power z^(d*l). -/
def sectionSum (z : R) (d : ℕ) (a : ι → ℕ → R) (n : ℕ) (i : ι) :=
  ∑ l ∈ Finset.range n, z^(d*l) * a i l

def block (x : ι → R) (p : MvPolynomial ι R) (a : ι → ℕ → R) (l : ℕ) :=
  ∑ i, derivAt x i p * a i l

lemma split_next (x : ι → R) (p : MvPolynomial ι R) (z : R) (d : ℕ)
    (a : ι → ℕ → R) (l : ℕ) :
    lin x (sectionSum z d a l) p =
      lin x (sectionSum z d a (l+1)) p + z^(d*l) * block x p a l := by
  unfold lin sectionSum block
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range_succ]
  ring

/-- The first new section is isolated modulo z^(d*n+r+1).
The lower order condition is on the combined block, not the individual terms. -/
theorem isolate (x : ι → R) (p : MvPolynomial ι R) (z : R) (d n r : ℕ)
    (a : ι → ℕ → R) (hd : 0 < d) (hr : r < d*n)
    (rel : eval x p = 0)
    (tail : ∀ m i, z^(d*m) ∣ x i - sectionSum z d a m i)
    (combined : ∀ l > n, z^r ∣ block x p a l) :
    z^(d*n+r+1) ∣ eval (sectionSum z d a n) p + z^(d*n) * block x p a n := by
  have hmod : d*n+r+1 ≤ d*n + d*n := by omega
  have hquad : z^(d*n+r+1) ∣ eval (sectionSum z d a n) p + lin x (sectionSum z d a n) p := by
    have h := linearize x _ _ (tail n) p
    rw [rel, sub_zero, pow_two, ← pow_add] at h
    exact dvd_trans (pow_dvd_pow z hmod) h
  have bound : ∀ k : ℕ, z^(d*n+r+1) ∣ lin x (sectionSum z d a (n+1+k)) p →
      z^(d*n+r+1) ∣ lin x (sectionSum z d a (n+1)) p := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro last
      apply ih
      rw [split_next]
      apply dvd_add last
      have lt := Nat.mul_lt_mul_of_pos_left (show n < n+1+k by omega) hd
      have hle : d*n+r+1 ≤ d*(n+1+k)+r := by omega
      apply dvd_trans (pow_dvd_pow z hle)
      rw [pow_add]
      exact mul_dvd_mul (dvd_refl _) (combined _ (by omega))
  have hlin : z^(d*n+r+1) ∣ lin x (sectionSum z d a (n+1)) p := by
    apply bound n
    have hle : d*n+r+1 ≤ d*(n+1+n) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    apply dvd_trans (pow_dvd_pow z hle)
    exact Finset.dvd_sum (fun i _ => dvd_mul_of_dvd_right (tail _ i) _)
  rw [split_next] at hquad
  convert dvd_sub hquad hlin using 1
  ring

end Truncation
#check Truncation.isolate
#print axioms Truncation.linearize
#print axioms Truncation.isolate

