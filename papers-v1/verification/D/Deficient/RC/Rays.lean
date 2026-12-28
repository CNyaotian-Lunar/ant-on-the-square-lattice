import Samples
import FullRank
noncomputable section
namespace AntPole.Counter
open ResidueRank PowerSeries Mixed Connect JetFormula
variable {K J γ : Type*} [Field K]

def mono (d : ℕ) (v : K) := C v * X^d

lemma ray_coeff (F : ℕ → Rat K) (d : ℕ) (hd : 0 < d) (v : K) (t : ℕ) :
    coeff t (substituted (mono d v) F) = ray F d (algebraMap K (Rat K) v) t := by
  have eq : embed (constants (mono d v)) = C (algebraMap K (Rat K) v) * X^d := by
    simp only [embed,constants,mono,map_mul,map_pow,map_C,map_X]
    rfl
  rw [substituted,eq,jet,coeff_mk,cut,map_sum]
  simp only [piece,pow_zero,one_mul,mul_pow,← map_pow,← pow_mul,coeff_C_mul,coeff_X_pow]
  unfold ray
  split
  · rename_i h
    rw [Finset.sum_eq_single_of_mem (t/d) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self _ _)))]
    · rw [if_pos (Nat.mul_div_cancel' h).symm,mul_one,map_pow]
    · intro i _ hi
      have he : t ≠ d*i := by
        rintro rfl
        exact hi (Nat.mul_div_cancel_left i hd).symm
      rw [if_neg he,mul_zero,mul_zero]
  · rename_i h
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (show t ≠ d*i from fun e => h ⟨i,e⟩),mul_zero,mul_zero]

variable [Fintype J]

theorem dependent (F : ℕ → Rat K) (g : γ → PowerSeries K)
    (v : J → K) (e : J → γ) (he : Function.Injective e)
    (d : ℕ) (hd : 0 < d) (hg : ∀ j, g (e j) = mono d (v j))
    (m : ℕ) (S : Finset ℕ) (a : K) (hv : ∀ j, v j ^ m = a)
    (rank : ¬ Full S v) (support : ∀ n, n%m ∉ S → F n = 0) :
    ∃ p : MvPolynomial γ (PowerSeries (Polynomial K)), p ≠ 0 ∧
      MvPolynomial.eval (fun i => substituted (g i) F) (MvPolynomial.map embed p) = 0 := by
  classical
  obtain ⟨z,⟨j,hj⟩,hz⟩ := deficient (K := Rat K) hv rank
  let w := fun j => C (Polynomial.C (z j))
  let p := ∑ i, MvPolynomial.C (w i) * MvPolynomial.X (e i)
  refine ⟨p,?_,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.eval
      (fun i => if i = e j then (1 : PowerSeries (Polynomial K)) else 0)) h
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,map_zero] at hh
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at hh
    · simp only [if_true,mul_one] at hh
      apply hj
      apply Polynomial.C_injective
      simpa [w] using congrArg (constantCoeff (R := Polynomial K)) hh
    · intro i _ hi
      rw [if_neg (fun h => hi (he h)),mul_zero]
  · ext t
    simp only [p,map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X,
      MvPolynomial.eval_C,MvPolynomial.eval_X,hg,map_zero]
    rw [← hz F support d hd t]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,embed,map_C,coeff_C_mul,ray_coeff F d hd]
    rfl
end AntPole.Counter
#print axioms AntPole.Counter.dependent
