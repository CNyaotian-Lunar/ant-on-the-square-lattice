import BlendLink
namespace Ant.Kaluza
open Finset
noncomputable section

theorem bound {a : ℕ → ℝ} {r : ℕ → ℚ} (norm : a 0 = 1)
    (dec : Antitone a) (diff : ∀ i, (r i : ℝ) = a i - a (i+1))
    {t : ℝ} (p : 0 < t) {m : ℝ} (n : ℕ) (low : m ≤ a n)
    (den : 0 < 1-t+t*m) :
    (∑ i ∈ range n, slope r i t) ≤ (1-m)/(1-t+t*m) := by
  have e : Antitone (blend a t) :=
    fun _ _ l => add_le_add_left (mul_le_mul_of_nonneg_left (dec l) p.le) _
  have h0 : blend a t 0 = 1 := by simp [blend,norm]
  have g := positiveInverse h0 e (bridge norm diff t)
  have cmp : (∑ i ∈ range (n+1), geom r t i) * (1-t+t*m) ≤ 1 := by
    rw [sum_mul]
    refine le_trans ?_ (le_of_eq (bridge norm diff t n))
    refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (g i))
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (le_trans low (dec (Nat.sub_le n i))) p.le) _
  rw [sum_range_succ',geomZero] at cmp
  have id : (∑ i ∈ range n, geom r t (i+1)) = t * ∑ i ∈ range n, slope r i t := by
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => (slopeGeom _ _ _).symm)
  rw [id] at cmp
  apply (le_div_iff₀ den).mpr
  apply le_of_mul_le_mul_left _ p
  linarith

#print axioms bound
end
end Ant.Kaluza
