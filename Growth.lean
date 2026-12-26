import Displace
namespace Ant.Kaluza
open Finset
noncomputable section

theorem trapped (p : ℚ) (hp : 0 < p) (ma : Moments (primal (renewal p)))
    (mb : Moments (geom (renewal p) 1)) (C : ℝ)
    (h : ∀ n, 4 / (p:ℝ)^2 * (msd p n : ℝ) ≤ C)
    (i : ℕ) : 1 ≤ geom (renewal p) 1 i * C := by
  have ub (n : ℕ) : ∑ j ∈ range n, primal (renewal p) j ≤ C :=
    (walkTotal p hp n).trans_le (h n)
  have hs := summable_of_sum_range_le ma.pos ub
  have e := dualLower ma.dec mb.dec (geomZero _ _) ma.pos mb.pos
    (fun k => congrFun (dualProd (renewal p)) k) hs i
  exact e.trans (mul_le_mul_of_nonneg_left (le_of_tendsto hs.hasSum.tendsto_sum_nat
    (Filter.Eventually.of_forall ub)) (mb.pos i))

theorem spreading (p : ℚ) (hp : 0 < p) (ma : Moments (primal (renewal p)))
    (m : ℝ) (h : ∀ n : ℕ, n * m ≤ 4 / (p:ℝ)^2 * (msd p n : ℝ))
    (i : ℕ) : m ≤ primal (renewal p) i := by
  let a := primal (renewal p)
  by_contra! lt
  obtain ⟨k,hk⟩ := exists_nat_gt ((∑ j ∈ range i, a j) / (m - a i))
  have t := (div_lt_iff₀ (sub_pos.mpr lt)).mp hk
  have l := h (i+k)
  rw [← walkTotal p hp, sum_range_add,Nat.cast_add] at l
  have u : (∑ j ∈ range k, a (i+j)) ≤ (k:ℝ) * a i := by
    apply le_trans (sum_le_sum (s := range k) (g := fun _ => a i) (fun j _ =>
      ma.dec (Nat.le_add_right i j)))
    simp
  have pos : 0 ≤ (i:ℝ)*m := mul_nonneg (Nat.cast_nonneg _) ((ma.pos i).trans lt.le)
  unfold a at *
  linarith
#print axioms trapped
#print axioms spreading
end
end Ant.Kaluza
