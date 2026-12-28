import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! S444: the exponential-polynomial step, including every tail of a progression. -/
noncomputable section
open Polynomial
namespace DomainProgression
variable {K ι : Type*} [CommRing K] [IsDomain K]

def delta (a b t : K) (p : K[X]) : K[X] :=
  C a * p.comp (X + C t) - C b * p

lemma shiftLC (t : K) (p : K[X]) :
    (p.comp (X + C t)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by simp), leadingCoeff_X_add_C, one_pow, mul_one]

lemma lower (t a : K) (ha : a ≠ 0) (p : K[X]) (hp : p ≠ 0) :
    (delta a a t p).degree < p.degree := by
  have hn : p.comp (X + C t) ≠ 0 := by
    intro he
    apply hp
    rw [← leadingCoeff_eq_zero, ← shiftLC t, he, leadingCoeff_zero]
  have hd : (C a * p.comp (X + C t)).degree = p.degree := by
    rw [degree_C_mul ha, degree_eq_natDegree hn, degree_eq_natDegree hp,
      natDegree_comp, natDegree_X_add_C, mul_one]
  have h := degree_sub_lt (hd.trans (degree_C_mul ha).symm)
    (mul_ne_zero (C_ne_zero.mpr ha) hn)
    (by rw [leadingCoeff_mul, leadingCoeff_mul, shiftLC])
  exact h.trans_eq hd

lemma retain (t a b : K) (hab : a ≠ b) (p : K[X]) (hz : delta a b t p = 0) :
    p = 0 := by
  have h := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp hz)
  rw [leadingCoeff_mul, leadingCoeff_mul, shiftLC, leadingCoeff_C, leadingCoeff_C] at h
  by_contra hp
  exact hab (mul_right_cancel₀ (mt leadingCoeff_eq_zero.mp hp) h)

variable [CharZero K]

theorem independent (s : Finset ι) (a : ι → K) (h r : ℕ) (hh : 0 < h)
    (ha : ∀ i, a i ≠ 0) (hi : Function.Injective (fun i => a i ^ h))
    (P : ι → K[X])
    (zero : ∀ k : ℕ, ∑ i ∈ s, a i ^ (r + h*k) * (P i).eval (↑(r + h*k : ℕ)) = 0) :
    ∀ i ∈ s, P i = 0 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simp
  | @insert i s his ih =>
    suffices rest : ∀ j ∈ s, P j = 0 by
      intro j hj
      rcases Finset.mem_insert.mp hj with eq | mem
      · subst j
        have inj : Function.Injective (fun k : ℕ => (↑(r + h*k : ℕ) : K)) := by
          intro k l e
          exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel (Nat.cast_injective e))
        apply (P i).eq_zero_of_infinite_isRoot
        apply (Set.infinite_range_of_injective inj).mono
        rintro _ ⟨k,rfl⟩
        have z := zero k
        rw [Finset.sum_insert his, Finset.sum_eq_zero (fun j hj => by
          rw [rest j hj, eval_zero, mul_zero]), add_zero] at z
        exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (ha i))
      · exact rest j mem
    generalize hd : (P i).degree = d
    induction d using WellFoundedLT.induction generalizing P with
    | ind d smaller =>
      by_cases hp : P i = 0
      · apply ih P
        intro k
        simpa only [Finset.sum_insert his, hp, eval_zero, mul_zero, zero_add] using zero k
      let Q := fun j => delta (a j ^ h) (a i ^ h) (h : K) (P j)
      have hq : (Q i).degree < d :=
        (lower (h : K) _ (pow_ne_zero h (ha i)) _ hp).trans_eq hd
      have zq : ∀ k : ℕ, ∑ j ∈ insert i s,
          a j ^ (r + h*k) * (Q j).eval (↑(r + h*k : ℕ)) = 0 := by
        intro k
        have hs := zero (k+1)
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc] at hs
        have ht : a i ^ h * (∑ j ∈ insert i s, a j ^ (r + h*k) *
            (P j).eval (↑(r + h*k : ℕ))) = 0 := by rw [zero k, mul_zero]
        refine Eq.trans ?_ (sub_eq_zero.mpr (hs.trans ht.symm))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Q, delta, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X,
          pow_add, Nat.cast_add]
        ring
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact his hj
      exact retain _ _ _ (hi.ne hji) _ (smaller _ hq Q zq rfl j hj)


/-- Arbitrarily late nonzero entries of the sampled sequence. -/
theorem unbounded_nonzero (s : Finset ι) (a : ι → K) (h r : ℕ) (hh : 0 < h)
    (ha : ∀ i, a i ≠ 0) (hi : Function.Injective (fun i => a i ^ h))
    (P : ι → K[X]) (nonzero : ∃ i ∈ s, P i ≠ 0) (N : ℕ) :
    ∃ k ≥ N, ∑ i ∈ s, a i ^ (r + h*k) * (P i).eval (↑(r + h*k : ℕ)) ≠ 0 := by
  obtain ⟨i,mem,ne⟩ := nonzero
  by_contra bad
  apply ne
  apply independent s a h (r + h*N) hh ha hi P _ i mem
  intro k
  rw [Nat.add_assoc, ← Nat.mul_add]
  by_contra nz
  exact bad ⟨N+k, Nat.le_add_right _ _, nz⟩

end DomainProgression
#print axioms DomainProgression.unbounded_nonzero
