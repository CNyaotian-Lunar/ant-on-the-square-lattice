import Progression
import Mathlib.LinearAlgebra.Basis.VectorSpace
open Polynomial
noncomputable section
namespace ResidueRank
variable {F K J I : Type*} [Field F] [Field K]

/-- Trivial kernel of the matrix with rows indexed by S. -/
def Full [Fintype J] (S : Finset ℕ) (v : J → F) : Prop :=
  ∀ z : J → F, (∀ s ∈ S, ∑ j, v j ^ s * z j = 0) → ∀ j, z j = 0

theorem extend [Fintype J] [Algebra F K] {S : Finset ℕ} {v : J → F}
    (h : Full S v) : Full S (fun j => algebraMap F K (v j)) := by
  classical
  intro z hz j
  let e := (Module.Free.chooseBasis F K).repr
  apply e.injective
  rw [map_zero]
  apply Finsupp.ext
  intro t
  have ht (s : ℕ) (hs : s ∈ S) : ∑ i, v i ^ s * e (z i) t = 0 := by
    have hh : ∑ i, v i ^ s • z i = 0 := by
      simpa only [Algebra.smul_def, map_pow] using hz s hs
    have he := congrArg e hh
    rw [map_zero, map_sum] at he
    simpa only [LinearEquiv.map_smul, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Finsupp.zero_apply] using congrArg (fun f => f t) he
  exact h (fun i => e (z i) t) ht j

def packet [Fintype J] (v : J → K) (P : J → K[X]) (s : ℕ) :=
  ∑ j, C (v j ^ s) * P j

theorem polynomialKernel [Fintype J] {S : Finset ℕ} {v : J → K}
    {P : J → K[X]} (h : Full S v)
    (hz : ∀ s ∈ S, packet v P s = 0) : ∀ j, P j = 0 := by
  intro j
  apply Polynomial.ext
  intro t
  rw [coeff_zero]
  apply h (fun i => (P i).coeff t) _ j
  intro s hs
  simpa only [packet, finset_sum_coeff, coeff_C_mul, coeff_zero] using
    congrArg (fun q : K[X] => q.coeff t) (hz s hs)

theorem affine [CharZero K] {P : K[X]} {m s : ℕ} (hm : 0 < m)
    (hz : P.comp (C (m:K)*X + C (s:K)) = 0) : P = 0 := by
  rcases comp_eq_zero_iff.mp hz with h|h
  · exact h
  · have h1 := congrArg (fun q : K[X] => q.coeff 1) h.2
    have hmn : (m:K) ≠ 0 := by exact_mod_cast hm.ne'
    simp [hmn] at h1

/-- External SML input, restricted to exponential polynomials.
No assertion of SML is introduced as an axiom. -/
def SML (K I : Type*) [Field K] [Fintype I] : Prop :=
  ∀ (a : I → K) (P : I → K[X]), (∀ i, a i ≠ 0) →
    (∀ N : ℕ, ∃ k ≥ N, ∑ i, a i ^ k * (P i).eval (k:K) = 0) →
    ∃ h r : ℕ, 0 < h ∧ ∀ k : ℕ,
      ∑ i, a i ^ (r+h*k) * (P i).eval (↑(r+h*k:ℕ)) = 0



section Grouping
variable [Fintype I] {J' : I → Type*} [∀ i, Fintype (J' i)]

def seq (v : ∀ i, J' i → K) (P : ∀ i, J' i → K[X]) (n : ℕ) :=
  ∑ i, ∑ j, v i j ^ n * (P i j).eval (n:K)

def family (v : ∀ i, J' i → K) (P : ∀ i, J' i → K[X]) (m s : ℕ) (i : I) :=
  (packet (v i) (P i) s).comp (C (m:K)*X + C (s:K))

theorem regroup {v : ∀ i, J' i → K} (P : ∀ i, J' i → K[X]) {a : I → K}
    {m : ℕ} (hv : ∀ i j, v i j ^ m = a i) (s k : ℕ) :
    seq v P (m*k+s) = ∑ i, a i ^ k * (family v P m s i).eval (k:K) := by
  unfold seq family packet
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C, eval_finset_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, pow_mul, hv, eval_mul, eval_C, Nat.cast_add, Nat.cast_mul, mul_assoc]

theorem criterion [CharZero K] (sml : SML K I)
    {m : ℕ} (hm : 0 < m) {S : Finset ℕ} {v : ∀ i, J' i → K} {a : I → K}
    (hv : ∀ i j, v i j ^ m = a i) (ha : ∀ i, a i ≠ 0)
    (sep : ∀ h : ℕ, 0 < h → Function.Injective (fun i => a i ^ h))
    (rank : ∀ i, Full S (v i)) {P : ∀ i, J' i → K[X]}
    (hz : ∀ s ∈ S, ∀ N : ℕ, ∃ k ≥ N, seq v P (m*k+s) = 0) :
    ∀ i j, P i j = 0 := by
  intro i
  apply polynomialKernel (rank i)
  intro s hs
  have hu : ∀ N : ℕ, ∃ k ≥ N,
      ∑ i, a i ^ k * (family v P m s i).eval (k:K) = 0 := by
    intro N
    obtain ⟨k,hk,h⟩ := hz s hs N
    exact ⟨k,hk,(regroup P hv s k).symm.trans h⟩
  obtain ⟨h,r,hh,hzero⟩ := sml a (family v P m s) ha hu
  exact affine hm (Progression.independent Finset.univ a h r hh ha (sep h hh)
    (family v P m s) hzero i (Finset.mem_univ i))

end Grouping


section Converse
variable [Fintype J] [Algebra F K]

/-- Coefficient t of the series obtained from H by y ↦ v y^d, d positive. -/
def ray (H : ℕ → K) (d : ℕ) (v : K) (t : ℕ) : K :=
  if d ∣ t then H (t/d) * v^(t/d) else 0

theorem cancellation {v : J → F} {m : ℕ} {a : F} {S : Finset ℕ}
    (hv : ∀ j, v j ^ m = a) {z : J → F}
    (hz : ∀ s ∈ S, ∑ j, v j ^ s * z j = 0)
    {n : ℕ} (hn : n % m ∈ S) : ∑ j, v j ^ n * z j = 0 := by
  calc
    _ = a ^ (n/m) * ∑ j, v j ^ (n%m) * z j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have he : v j ^ n = a ^ (n/m) * v j ^ (n%m) := by
        rw [← hv j, ← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [he,mul_assoc]
    _ = 0 := by rw [hz _ hn, mul_zero]

theorem deficient {v : J → F} {m : ℕ} {a : F} {S : Finset ℕ}
    (hv : ∀ j, v j ^ m = a) (h : ¬ Full S v) :
    ∃ z : J → F, (∃ j, z j ≠ 0) ∧
      ∀ (H : ℕ → K), (∀ n, n % m ∉ S → H n = 0) →
      ∀ d : ℕ, 0 < d → ∀ t : ℕ,
        ∑ j, algebraMap F K (z j) * ray H d (algebraMap F K (v j)) t = 0 := by
  classical
  unfold Full at h
  push_neg at h
  obtain ⟨z,hz,hnz⟩ := h
  refine ⟨z,hnz,?_⟩
  intro H hs d _ t
  by_cases hd : d ∣ t
  · by_cases ht : (t/d)%m ∈ S
    · have hc := cancellation hv hz ht
      calc
        _ = H (t/d) * algebraMap F K (∑ j, v j ^ (t/d) * z j) := by
          rw [map_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [ray,if_pos hd,map_mul,map_pow]
          ring
        _ = _ := by rw [hc,map_zero,mul_zero]
    · simp [ray,hd,hs _ ht]
  · simp [ray,hd]

end Converse


/-- Pole indexing starts at j=0 instead of j=1. -/
def point (n j : ℕ) := 2^n * (2*j+3)

theorem unique_point {n l j k : ℕ} (h : point n j = point l k) :
    n = l ∧ j = k := by
  unfold point at h
  induction n generalizing l with
  | zero =>
    cases l with
    | zero => simp at h; omega
    | succ l =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
  | succ n ih =>
    cases l with
    | zero =>
      rw [pow_zero, one_mul, pow_succ', mul_assoc] at h
      omega
    | succ l =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
      obtain ⟨hn,hj⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h)
      exact ⟨congrArg Nat.succ hn,hj⟩

section Poles
variable [CharZero K]
def denom (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (n+1), (X - C (point n j : K))

def numer (K : Type*) [Field K] (n : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (n+1),
    ∏ k ∈ (Finset.range (n+1)).erase j, (X - C (point n k : K))

theorem fresh (K : Type*) [Field K] [CharZero K] {n j : ℕ} (hj : j ≤ n) :
    (denom K n).eval (point n j : K) = 0 ∧
    (numer K n).eval (point n j : K) ≠ 0 ∧
    ∀ l : ℕ, l < n → (denom K l).eval (point n j : K) ≠ 0 := by
  classical
  have hmem : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have hpt (l k : ℕ) (hh : (point n j:K) - (point l k:K) = 0) :
      n = l ∧ j = k := unique_point (Nat.cast_injective (sub_eq_zero.mp hh))
  constructor
  · simp only [denom, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero hmem (sub_self _)
  constructor
  · simp only [numer, eval_finset_sum, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.sum_eq_single_of_mem j hmem]
    · apply Finset.prod_ne_zero_iff.mpr
      intro k hk he
      exact (Finset.mem_erase.mp hk).1 (hpt n k he).2.symm
    · intro k _ hk
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.symm,hmem⟩) (sub_self _)
  · intro l hl
    simp only [denom, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro k _ he
    exact hl.ne (hpt l k he).1.symm
end Poles

/-- A degree obstruction on every sufficiently late nonzero term gives the
unbounded zero set required by the rank argument. -/
theorem lateZero {f : ℕ → K} {count : ℕ → ℕ} {B N₀ : ℕ}
    (hun : ∀ T : ℕ, ∃ k, T < count k)
    (bound : ∀ k ≥ N₀, f k ≠ 0 → count k ≤ B) :
    ∀ N : ℕ, ∃ k ≥ N, f k = 0 := by
  intro N
  let T := (Finset.range (max N N₀)).sup count
  obtain ⟨k,hk⟩ := hun (max T B)
  have he : max N N₀ ≤ k := by
    by_contra! hl
    have hu : count k ≤ T := Finset.le_sup (f := count) (Finset.mem_range.mpr hl)
    exact (not_lt_of_ge (hu.trans (le_max_left T B))) hk
  refine ⟨k,(le_max_left _ _).trans he,?_⟩
  by_contra h
  exact (not_lt_of_ge ((bound k ((le_max_right _ _).trans he) h).trans (le_max_right T B))) hk

theorem rankTest [Fintype I] {J' : I → Type*} [∀ i, Fintype (J' i)]
    [CharZero K] [Algebra F K] (sml : SML K I)
    {m : ℕ} (hm : 0 < m) {S : Finset ℕ} {v : ∀ i, J' i → F} {a : I → K}
    (hv : ∀ i j, (algebraMap F K (v i j)) ^ m = a i) (ha : ∀ i, a i ≠ 0)
    (sep : ∀ h : ℕ, 0 < h → Function.Injective (fun i => a i ^ h))
    (rank : ∀ i, Full S (v i)) {P : ∀ i, J' i → K[X]}
    {count : ℕ → ℕ} {B N₀ : ℕ}
    (hun : ∀ s ∈ S, ∀ T : ℕ, ∃ k, T < count (m*k+s))
    (bound : ∀ n ≥ N₀, seq (fun i j => algebraMap F K (v i j)) P n ≠ 0 → count n ≤ B) :
    ∀ i j, P i j = 0 := by
  apply criterion sml hm hv ha sep (fun i => extend (rank i))
  intro s hs
  apply lateZero (count := fun k => count (m*k+s)) (B := B) (N₀ := N₀) (hun s hs)
  intro k hk
  exact bound (m*k+s) (hk.trans ((Nat.le_mul_of_pos_left k hm).trans (Nat.le_add_right _ _)))

#check rankTest
#print SML
#print axioms rankTest

#check criterion
#check deficient
#check fresh
#print axioms extend
#print axioms criterion
#print axioms deficient
#print axioms fresh
end ResidueRank

