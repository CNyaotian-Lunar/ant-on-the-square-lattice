import Moving
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.FieldSimp
open Filter Topology
noncomputable section
namespace AntMoving

def root (q : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (q:ℂ))

lemma primitive {q : ℕ} (hq : 0 < q) (n : ℕ) : root q ^ n = 1 ↔ q ∣ n := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  unfold root
  rw [← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    have he : (n:ℂ) = (q:ℂ)*k := by
      apply mul_right_cancel₀ ht
      rw [← mul_div_assoc, div_eq_iff hq'] at hk
      rw [hk]
      ring
    apply Int.natCast_dvd_natCast.mp
    exact ⟨k,by exact_mod_cast he⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    field_simp

lemma rootUnit {q : ℕ} (hq : 0 < q) : ‖root q‖ = 1 := by
  have h := (primitive hq q).mpr dvd_rfl
  have hh := congrArg norm h
  rw [norm_pow,norm_one] at hh
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hq.ne').mp (by simpa using hh)

lemma rootInj {q : ℕ} (hq : 0 < q) : Function.Injective (fun i : Fin q => root q ^ (i:ℕ)) := by
  have le (i j : Fin q) (he : root q ^ (i:ℕ) = root q ^ (j:ℕ)) : i ≤ j := by
    by_contra! h
    have hn : root q ≠ 0 := norm_ne_zero_iff.mp (by rw [rootUnit hq]; norm_num)
    have hp : root q ^ ((i:ℕ)-(j:ℕ)) = 1 := by
      rw [pow_sub₀ _ hn h.le,he,mul_inv_cancel₀ (pow_ne_zero _ hn)]
    have hj : (j:ℕ) < i := h
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hj) ((primitive hq _).mp hp)
    omega
  exact fun i j h => le_antisymm (le i j h) (le j i h.symm)

lemma cancel {q n : ℕ} (hq : 0 < q) (hn : ¬ q ∣ n) :
    ∑ i : Fin q, (root q ^ (i:ℕ)) ^ n = 0 := by
  have he : (root q ^ n)^q = 1 := by
    rw [← pow_mul]
    exact (primitive hq _).mpr (dvd_mul_left _ _)
  have hd := geom_sum_mul (root q ^ n) q
  rw [he,sub_self] at hd
  have hsum := (mul_eq_zero.mp hd).resolve_right
    (sub_ne_zero.mpr ((primitive hq n).not.mpr hn))
  rw [Finset.sum_range] at hsum
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul,← pow_mul,mul_comm]


theorem shortStarts {q : ℕ} (hq : 2 ≤ q) :
    {n : ℕ | 0 < n ∧ ∀ j < q-1, ¬q ∣ (n+j)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hmul : N ≤ q*N := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨q*N+1,⟨by omega,?_⟩,by omega⟩
  intro j hj
  rw [Nat.add_assoc,← Nat.dvd_add_iff_right (dvd_mul_right q N)]
  exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega

theorem seriesCancel {R : Type*} [CommRing R] [Algebra ℂ R] {q : ℕ} (hq : 0 < q)
    (H : ℕ → R) (support : ∀ n, q ∣ n → H n = 0) (n : ℕ) :
    ∑ i : Fin q, H n * (algebraMap ℂ R (root q ^ (i:ℕ))) ^ n = 0 := by
  by_cases hn : q ∣ n
  · simp [support n hn]
  · simp only [← map_pow,← Finset.mul_sum,← map_sum,cancel hq hn,map_zero,mul_zero]

theorem sharp {q : ℕ} (hq : 2 ≤ q) :
    ∃ (z : Fin q → ℂ) (J : Set ℕ),
      Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
      {n : ℕ | 0 < n ∧ ∀ j < q-1, n+j ∈ J}.Infinite ∧
      (∀ n ∈ J, ∑ i, z i ^ n = 0) ∧
      (∀ n, q ∣ n → ∑ i, z i ^ n = (q:ℂ)) := by
  have h : 0 < q := by omega
  refine ⟨fun i => root q ^ (i:ℕ),{n | ¬q ∣ n},rootInj h,?_,shortStarts hq,
    fun _ hn => cancel h hn,?_⟩
  · intro i
    simp [norm_pow,rootUnit h]
  · intro n hn
    have he : ∀ i : Fin q, (root q ^ (i:ℕ)) ^ n = 1 := by
      intro i
      rw [← pow_mul]
      exact (primitive h _).mpr (dvd_mul_of_dvd_right hn _)
    simp [he]

#check sharp
#check seriesCancel
#print axioms sharp
#print axioms seriesCancel
end AntMoving
