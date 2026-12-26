import Blend
namespace Ant.Kaluza
noncomputable section
open Finset

theorem castSum (n : ℕ) (f : ℕ → ℚ) :
    (qsum (List.range n) f : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [qsum]
  | succ n ih =>
    unfold qsum at *
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,sum_range_succ]
    simp

theorem high (r : ℕ → ℚ) (k n : ℕ) (h : n < k) : powerCoeff r k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [powerCoeff]
    apply Rat.cast_injective (α := ℝ)
    rw [castSum,Rat.cast_zero]
    apply sum_eq_zero
    intro i hi
    have t := mem_range.mp hi
    simp [ih (n-(i+1)) (by omega)]

def geom (r : ℕ → ℚ) (t : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), t^k * (powerCoeff r k n : ℝ)

theorem extend (r : ℕ → ℚ) (t : ℝ) (n m : ℕ) (h : n < m) :
    (∑ k ∈ range m, t^k * (powerCoeff r k n : ℝ)) = geom r t n := by
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have v : n < i := by simp at hi; omega
  simp [high r i n v]

theorem geomZero (r : ℕ → ℚ) (t : ℝ) : geom r t 0 = 1 := by simp [geom,powerCoeff]

theorem geomStep (r : ℕ → ℚ) (t : ℝ) (n : ℕ) :
    geom r t (n+1) = ∑ i ∈ range (n+1), t * (r i : ℝ) * geom r t (n-i) := by
  rw [geom]
  rw [sum_range_succ']
  simp only [show powerCoeff r 0 (n+1) = 0 by simp [powerCoeff], Rat.cast_zero,
    mul_zero,add_zero]
  simp only [powerCoeff,castSum,mul_sum,Rat.cast_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← extend r t (n-i) (n+1) (by omega),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show n+1-(i+1)=n-i by omega,pow_succ]
  ring
#print axioms geomStep
end
end Ant.Kaluza
