import RenewDet
namespace Ant.Kaluza
open Finset
noncomputable section
theorem renewalMoments {b r : ℕ → ℝ} (h : FirstReturn b r) (norm : b 0 = 1)
    (mr : Moments r) (pos : ∀ i, 0 ≤ b i) (dec : ∀ i, b (i+1) ≤ b i) : Moments b := by
  refine ⟨pos,dec,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply detStep h norm mr n
    intro j le
    induction n, le using Nat.le_induction with
    | base => exact ih j (by omega)
    | succ n l ind =>
      rcases (pos n).eq_or_lt with z|p
      · have e := le_antisymm ((dec n).trans z.ge) (pos _)
        rw [e,mul_zero]
        exact mul_nonneg (pos _) (pos _)
      · apply le_of_mul_le_mul_right _ p
        have w := ind (fun i hi => ih i (by omega))
        linarith [mul_le_mul_of_nonneg_right w (pos (n+1)),
          mul_le_mul_of_nonneg_left (ih n (by omega)) (pos j)]

theorem dualFromTail {r : ℕ → ℚ} (a : Moments (primal r))
    (mr : Moments (fun i => (r i:ℝ))) : Moments (geom r 1) := by
  have c (n : ℕ) : Continuous (fun t => geom r t n) :=
    continuous_finset_sum _ fun i _ => (continuous_id.pow i).mul continuous_const
  have good (n : ℕ) : 0 ≤ geom r 1 (n+1) ∧ geom r 1 (n+1) ≤ geom r 1 n := by
    have closed : IsClosed {t | 0 ≤ geom r t (n+1) ∧ geom r t (n+1) ≤ geom r t n} :=
      (isClosed_le continuous_const (c (n+1))).inter (isClosed_le (c (n+1)) (c n))
    have z : primal r 0 = 1 := by simp [primal]
    have sub : Set.Ico (0:ℝ) 1 ⊆ {t | 0 ≤ geom r t (n+1) ∧ geom r t (n+1) ≤ geom r t n} :=
      fun t ht => blendRule z a.pos a.dec a.ratio ht.1 ht.2 (bridge z (diffA r) t) n
    apply closure_minimal sub closed
    rw [closure_Ico (zero_ne_one)]
    exact ⟨zero_le_one,le_rfl⟩
  refine renewalMoments ?_ (geomZero r 1) mr ?_ (fun i => (good i).2)
  · intro n
    simpa only [one_mul] using geomStep r 1 n
  · rintro (_|i)
    · rw [geomZero]; exact zero_le_one
    · exact (good i).1
#print axioms dualFromTail
end
end Ant.Kaluza
