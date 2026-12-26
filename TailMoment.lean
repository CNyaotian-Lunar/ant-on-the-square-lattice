import RankOne
open Filter Topology Finset
namespace Ant.Kaluza
noncomputable section
theorem tailMoment {a r : ℕ → ℝ} (ma : ∀ n, 0 ≤ a n)
    (mr : Moments r) (d : ∀ i, r i = a i - a (i+1)) : Moments a := by
  have sm : Summable r := by
    apply summable_of_sum_range_le mr.pos (c := a 0)
    intro n
    simp only [d,sum_range_sub']
    exact sub_le_self _ (ma n)
  refine ⟨ma,fun n => sub_nonneg.mp ((d n) ▸ mr.pos n),?_⟩
  intro i
  have each (k : ℕ) :
      r (i+1) * a i ≤ r i * a (i+1) + r i * r (i+k) := by
    have e : r (i+1) * (∑ j ∈ range k, r (i+j)) ≤
        r i * ∑ j ∈ range k, r (i+j+1) := by
      rw [mul_sum,mul_sum]
      exact sum_le_sum (fun j _ => mr.ratio i (i+j) (by omega))
    have eq (n : ℕ) : ∑ j ∈ range k, r (n+j) = a n - a (n+k) := by
      simpa only [d,Nat.add_assoc,Nat.add_zero] using sum_range_sub' (fun j => a (n+j)) k
    simp_rw [show ∀ j, i+j+1 = i+1+j by intro j; omega] at e
    rw [eq,eq,show i+1+k = i+k+1 by omega] at e
    rw [d (i+k)]
    linarith [mul_le_mul_of_nonneg_right (mr.step i) (ma (i+k))]
  have lim : Tendsto (fun k => r i * a (i+1) + r i * r (i+k)) atTop
      (𝓝 (r i * a (i+1))) := by
    simpa using (tendsto_const_nhds (x := r i * a (i+1))).add
      ((sm.tendsto_atTop_zero.comp (tendsto_atTop_mono (f := id)
        (g := fun k => i+k) (fun k => Nat.le_add_left k i) tendsto_id)).const_mul (r i))
  have e := ge_of_tendsto lim (Eventually.of_forall each)
  rw [d,d] at e
  linarith
#print axioms tailMoment
end
end Ant.Kaluza
