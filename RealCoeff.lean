import RealAnt
namespace Ant.Site.Paper
open MeasureTheory Finset Ant.BV
noncomputable section
def r (n : ℕ) (p : ℝ) :=
  4 * (2*M (n+1) p - M n p - M (n+2) p) / p^2
def power : ℕ → ℕ → ℝ → ℝ
  | 0,n,_ => if n = 0 then 1 else 0
  | k+1,n,p => ∑ i ∈ range n, r i p * power k (n-(i+1)) p
def logarithmic (n : ℕ) (p : ℝ) :=
  ∑ k ∈ range n, (n:ℝ) * power (k+1) n p / ((k:ℝ)+1)
theorem castPower (q : ℚ) (k n : ℕ) : power k n q = (powerCoeff (renewal q) k n : ℝ) := by
  induction k generalizing n with
  | zero => by_cases h : n = 0 <;> simp [power,powerCoeff,h]
  | succ k ih =>
    rw [power,powerCoeff,Ant.Kaluza.castSum]
    simp only [r,rationalM,ih,renewal]
    push_cast; rfl
theorem contR (n : ℕ) {u : ℝ} : ContinuousOn (r n) (Set.Ioo 0 u) := by
  unfold r
  apply ContinuousOn.div
  · exact (continuous_const.mul (((continuous_const.mul (contM _)).sub (contM _)).sub (contM _))).continuousOn
  · fun_prop
  · exact fun p hp => pow_ne_zero _ (ne_of_gt hp.1)
theorem contPower (k n : ℕ) {u : ℝ} : ContinuousOn (power k n) (Set.Ioo 0 u) := by
  induction k generalizing n with
  | zero => simp only [power]; exact continuousOn_const
  | succ k ih =>
    simp only [power]
    exact continuousOn_finset_sum _ fun i _ => (contR i).mul (ih _)
theorem logDensity (n : ℕ) (p : ℝ) (hp : 0 < p) :
    logarithmic (n+1) p = density n p := by
  have a : ContinuousOn (logarithmic (n+1)) (Set.Ioo 0 (p+1)) :=
    continuousOn_finset_sum _ (fun k _ => (continuousOn_const.mul (contPower _ _)).div_const _)
  have d : ContinuousOn (density n) (Set.Ioo 0 (p+1)) := (contEval _).continuousOn
  have e (q : ℚ) (h : (q:ℝ) ∈ Set.Ioo 0 (p+1)) : logarithmic (n+1) q = density n q := by
    rw [densityRat _ _ (Rat.cast_pos.mp h.1),Ant.Kaluza.actual]
    simp only [logarithmic,castPower,Ant.Kaluza.logD,Ant.Kaluza.pw]
  have m : p ∈ Set.Ioo 0 (p+1) := ⟨hp,by linarith⟩
  exact le_antisymm (transfer a d (fun q h => (e q h).le) p m)
    (transfer d a (fun q h => (e q h).ge) p m)
#print axioms logDensity
end
end Ant.Site.Paper
