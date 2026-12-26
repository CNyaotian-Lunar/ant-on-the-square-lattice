import BandRate
namespace Ant.Site
open MeasureTheory Filter
noncomputable section
def seedVal : ℝ := 1/(1600*6561^2)
theorem seedPos : 0 < seedVal := by unfold seedVal; norm_num
theorem bandIter {p : unitInterval} {b : Bool} {n : ℕ} (hn : 0 < n)
    (h : prob p (band b origin n) ≤ seedVal) (j : ℕ) :
    prob p (band b origin (20^j*n)) ≤ seedVal * ((1:ℝ)/1600)^j := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ' (20:ℕ),mul_assoc]
    have z := bandRate p b (show 0 < 20^j*n by positivity)
    have a : prob p (band b origin (20^j*n)) ≤ seedVal :=
      ih.trans (mul_le_of_le_one_right seedPos.le (pow_le_one₀ (by norm_num) (by norm_num)))
    have t := mul_le_mul a ih measureReal_nonneg seedPos.le
    apply z.trans
    rw [pow_succ ((1:ℝ)/1600)]
    unfold seedVal at *
    linarith only [t]
theorem thetaBand (p : unitInterval) (n : ℕ) : theta p.val ≤ prob p (band true origin n) := by
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u t
  obtain ⟨y,o,a⟩ := (escapeFin (openAt p.val u)).mp t (block origin (4*n))
  refine ⟨origin,by simp [inBlock,near],y,?_,?_⟩
  · rw [litTrail]
    have z : (fun x => config p u x = true) = openAt p u := by
      funext x; simp [config,openAt]
    unfold light
    rw [z]
    exact a
  · rw [inBlock] at o
    unfold radius near at *
    omega
theorem seedTheta {p : unitInterval} {n : ℕ} (hn : 0 < n)
    (h : prob p (band true origin n) ≤ seedVal) : theta p.val ≤ 0 := by
  have m := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/1600) (by norm_num : (1:ℝ)/1600 < 1)).const_mul seedVal
  rw [mul_zero] at m
  exact ge_of_tendsto m (Eventually.of_forall (fun j => (thetaBand p _).trans (bandIter hn h j)))
#print axioms seedTheta
end
end Ant.Site
