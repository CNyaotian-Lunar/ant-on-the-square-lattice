import RealCoeff
namespace Ant.Site.Paper
open MeasureTheory Finset Ant.BV
noncomputable section
def d : ℕ → ℝ → ℝ
  | 0,_ => 0
  | n+1,p => if p = 0 then density n 0 else logarithmic (n+1) p
theorem d_eq (n : ℕ) {p : ℝ} (h : 0 ≤ p) : d (n+1) p = density n p := by
  rw [d]
  split
  · subst p; rfl
  · exact logDensity n p (by grind)
def A (n : ℕ) : ℝ := ∫ p in (0:ℝ)..1, d n p
def increment (n : ℕ) := A (n+1) - A n
theorem integral_eq (n : ℕ) : A n = (signedPartial n : ℝ) := by
  cases n with
  | zero => simp [A,d,signedPartial]
  | succ n =>
    rw [← densityArea n]
    apply intervalIntegral.integral_congr
    intro p t
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at t
    exact d_eq n t.1
theorem increment_eq (n : ℕ) : increment n = (term (n+1) : ℝ) := by
  rw [increment,integral_eq,integral_eq,signedPartial,Rat.cast_add]; ring
theorem walkThreshold : HasSum increment pc ∧ Summable (fun n => |increment n|) := by
  have e : increment = series := funext increment_eq
  rw [e]
  exact Grid.antThreshold
theorem notWordAbsolute : ¬ Summable (fun n => (layer (n+1) : ℝ)) := by
  intro h
  have g : ∀ n, (absPartial n : ℝ) = ∑ i ∈ range n, (layer (i+1) : ℝ) := by
    intro n; induction n with
    | zero => simp [absPartial]
    | succ n ih => rw [absPartial,Rat.cast_add,ih,sum_range_succ]
  have a := h.hasSum.tendsto_sum_nat
  obtain ⟨C,hc⟩ := a.bddAbove_range
  obtain ⟨q,r⟩ := exists_rat_gt C
  obtain ⟨n,t⟩ := Ant.unbounded q
  have m := (Rat.cast_lt (K := ℝ)).mpr t
  rw [g] at m
  exact (hc (Set.mem_range_self n)).not_gt (r.trans m)
#print axioms walkThreshold
#print axioms notWordAbsolute
end
end Ant.Site.Paper
