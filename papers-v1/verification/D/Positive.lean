import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
open Polynomial Filter Topology

namespace PositiveBases

lemma inv_nat : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp tendsto_one_div_atTop_nhds_zero_nat

lemma geometric (r : ℝ) (hr : 0 ≤ r) (hl : r < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℂ)^j * (r : ℂ)^n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_pow_const_mul_const_pow_of_lt_one j hr hl)

lemma small (r : ℝ) (hr : 0 ≤ r) (hl : r < 1) (p : ℂ[X]) (d : ℕ) :
    Tendsto (fun n : ℕ => (r : ℂ)^n * p.eval (n : ℂ) * ((n : ℂ)⁻¹)^d)
      atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (r : ℂ)^n * p.eval (n : ℂ)) atTop (𝓝 0) := by
    have t := tendsto_finset_sum (Finset.range (p.natDegree+1))
      (fun j _ => (geometric r hr hl j).const_mul (p.coeff j))
    simp only [mul_zero, Finset.sum_const_zero] at t
    apply t.congr'
    filter_upwards with n
    rw [eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  simpa using h.mul (inv_nat.pow d)

lemma leading (p : ℂ[X]) :
    Tendsto (fun n : ℕ => p.eval (n : ℂ) * ((n : ℂ)⁻¹)^p.natDegree)
      atTop (𝓝 p.leadingCoeff) := by
  let d := p.natDegree
  have aux (j : ℕ) (hj : j ∈ Finset.range d) :
      Tendsto (fun n : ℕ => p.coeff j * ((n : ℂ)⁻¹)^(d-j)) atTop (𝓝 0) := by
    have hn : d-j ≠ 0 := (Nat.sub_pos_of_lt (Finset.mem_range.mp hj)).ne'
    simpa [zero_pow hn] using (inv_nat.pow (d-j)).const_mul (p.coeff j)
  have t := tendsto_finset_sum (Finset.range d) aux
  simp only [Finset.sum_const_zero] at t
  have l := t.add_const (p.coeff d)
  rw [zero_add] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [eval_eq_sum_range, Finset.sum_range_succ, add_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    change _ = _ * ((n : ℂ)⁻¹)^d
    rw [← pow_mul_pow_sub (n : ℂ)⁻¹ (Finset.mem_range.mp hj).le, inv_pow (n : ℂ) j,
      ← mul_assoc, mul_assoc (p.coeff j), mul_inv_cancel₀ (pow_ne_zero j h), mul_one]
  · rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h), mul_one]

theorem eventual_ne_zero {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hi : Function.Injective a)
    (P : ι → ℂ[X]) (hp : ∃ i ∈ s, P i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ s, (a i : ℂ)^n * (P i).eval (n : ℂ) ≠ 0 := by
  classical
  obtain ⟨j,hj,hpj⟩ := hp
  obtain ⟨i,hi',hm⟩ := Finset.exists_max_image (s.filter (fun k => P k ≠ 0)) a
    ⟨j, Finset.mem_filter.mpr ⟨hj,hpj⟩⟩
  obtain ⟨hsi,hpi⟩ := Finset.mem_filter.mp hi'
  let d := (P i).natDegree
  let f := fun k (n : ℕ) => ((a k / a i : ℝ) : ℂ)^n * (P k).eval (n : ℂ) * ((n : ℂ)⁻¹)^d
  have low (k) (hk : k ∈ s.erase i) : Tendsto (f k) atTop (𝓝 0) := by
    obtain ⟨hne,hsk⟩ := Finset.mem_erase.mp hk
    by_cases pk : P k = 0
    · simp [f, pk]
    have lt := lt_of_le_of_ne (hm k (Finset.mem_filter.mpr ⟨hsk,pk⟩)) (hi.ne hne)
    exact small _ (div_nonneg (ha k hsk).le (ha i hsi).le)
      ((div_lt_one (ha i hsi)).mpr lt) _ _
  have top : Tendsto (f i) atTop (𝓝 (P i).leadingCoeff) := by
    simpa only [f, div_self (ha i hsi).ne', Complex.ofReal_one, one_pow, one_mul, d] using leading (P i)
  have l := (tendsto_finset_sum _ low).add top
  simp only [Finset.sum_const_zero, zero_add] at l
  filter_upwards [l.eventually_ne (mt leadingCoeff_eq_zero.mp hpi)] with n hn
  intro hz
  apply hn
  rw [Finset.sum_erase_add _ (fun k => f k n) hsi]
  calc
    _ = (∑ k ∈ s, (a k : ℂ)^n * (P k).eval (n : ℂ)) *
        (((a i : ℂ)^n)⁻¹ * ((n : ℂ)⁻¹)^d) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      unfold f
      rw [Complex.ofReal_div, div_pow, div_eq_mul_inv]
      ring
    _ = 0 := by rw [hz, zero_mul]


/-- A single nontrivial coefficient sequence prevents unboundedly many distinct roots.
The degree bound is uniform and no progression is imposed. -/
theorem sparse_obstruction {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hi : Function.Injective a)
    (P : ι → ℂ[X]) (hp : ∃ i ∈ s, P i ≠ 0)
    (num : ℕ → ℂ[X]) (j D : ℕ)
    (selected : ∀ n : ℕ, (num n).coeff j = ∑ i ∈ s, (a i : ℂ)^n * (P i).eval (n : ℂ))
    (deg : ∀ n, (num n).natDegree ≤ D)
    (Z : ℕ → Finset ℂ) (roots : ∀ n, ∀ z ∈ Z n, (num n).eval z = 0) :
    ∃ B : ℕ, ∀ n, (Z n).card ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_ne_zero s a ha hi P hp)
  refine ⟨max D (∑ k ∈ Finset.range N, (Z k).card), fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact le_max_of_le_right (Finset.single_le_sum (f := fun k => (Z k).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h))
  apply le_max_of_le_left
  by_contra! bad
  have hn := (num n).eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (Z n) (roots n) (lt_of_le_of_lt (deg n) bad)
  apply hN n h
  rw [← selected n, hn, coeff_zero]

end PositiveBases
#check PositiveBases.eventual_ne_zero
#check PositiveBases.sparse_obstruction
#print axioms PositiveBases.eventual_ne_zero
#print axioms PositiveBases.sparse_obstruction

