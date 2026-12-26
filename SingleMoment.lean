import RenewMom
import Stretched
namespace Ant.Site
open Ant.Kaluza Finset MeasureTheory
noncomputable section

theorem worldNonneg (ω : Env) (n : ℕ) (x : Point) : 0 ≤ worldSum ω n x := by
  induction n generalizing x with
  | zero => exact mul_self_nonneg _
  | succ n ih =>
    rw [worldSum]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by decide) (ih _)) (ih _)) (ih _)) (ih _)) (ih _)

theorem msdNonneg (p : ℚ) (hp : 0 < p) (lt : p < 1) (n : ℕ) : 0 ≤ (msd p n : ℝ) := by
  let u : unitInterval := ⟨p,by exact_mod_cast hp.le, by exact_mod_cast lt.le⟩
  rw [annealed p u rfl n]
  apply div_nonneg _ (by positivity)
  exact integral_nonneg (fun x => Int.cast_nonneg.mpr (worldNonneg _ _ _))

def CorrLaw := ∀ p : ℚ, 0 < p → p < 1 → Moments (fun i => (renewal p i : ℝ))

theorem singleMoment (lawR : CorrLaw) : MomentLaw := by
  intro p hp lt
  have mr := lawR p hp lt
  have ma : Moments (primal (renewal p)) := by
    refine tailMoment ?_ mr (diffA (renewal p))
    intro i
    let a := primal (renewal p)
    have d : Antitone a := antitone_nat_of_succ_le (fun j =>
      sub_nonneg.mp ((diffA (renewal p) j) ▸ mr.pos j))
    by_contra! e
    obtain ⟨k,hk⟩ := exists_nat_gt ((∑ j ∈ range i, a j) / (-a i))
    have t := (div_lt_iff₀ (neg_pos.mpr e)).mp hk
    have pos : 0 ≤ ∑ j ∈ range (i+k), a j := by
      unfold a
      rw [walkTotal _ hp]
      exact mul_nonneg (by positivity) (msdNonneg p hp lt _)
    have u : (∑ j ∈ range k, a (i+j)) ≤ (k:ℝ) * a i := by
      apply le_trans (sum_le_sum (s := range k) (g := fun _ => a i)
        (fun j _ => d (Nat.le_add_right i j)))
      simp
    rw [sum_range_add] at pos
    unfold a at *
    linarith
  exact ⟨ma,dualFromTail ma mr⟩
#print axioms singleMoment
end
end Ant.Site
