import TrialResidual
open Finset AntCycle AntW AntGlue AntBridge ActualP1 Filter Real
noncomputable section
namespace AntTrial
variable {R N : ℕ} {p : ℝ} {a : Shape → ℝ}

theorem scale {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hp : 0 ≤ p) (hu : p ≤ 1) (f : (J → Bool) → ℝ) (g : (I → Bool) → ℝ) (a : ℝ)
    (e : I → J) (he : Function.Injective e)
    (hh : ∀ x, f x ≤ a * g (x ∘ e)) : avg p f ≤ a * avg p g := by
  have h := reduce hp hu f (fun _ => 0) g a e he (by simpa using hh)
  simpa [avg] using h

theorem mse_bound (hp : 0 < p) (hu : p < 1) (ha : Represents p R a) (d : Bool) :
    Site.mse p (box R) 0 (trans d) (imposed d) a ≤
      (if d then (1:ℝ) else 0) * avg p (hit (bad R)) / p^2 := by
  rw [← condition_eq p hp a d,conditional,open_mass]
  exact div_le_div_of_nonneg_right (scale hp.le hu.le (planeCost (R:=R) (pot p a) d)
    (hit (bad R)) _ pull (pull_inj R) (residual ha d)) (sq_nonneg _)

theorem low_bound (hp : 0 < p) (hu : p < 1) (ha : Represents p R a) :
    low (takeCol N R a) p ≤ avg p (hit (bad R)) / p^2 := by
  unfold low
  simp only [layer_eq,mul_sum]
  rw [sum_comm,Fintype.sum_bool]
  have h (d : Bool) := (low_dir (N:=N) (R:=R) hp hu a d).trans (mse_bound hp hu ha d)
  have h' := add_le_add (h true) (h false)
  simpa [Site.odds,AntP1.odds] using h'

theorem centroid_of_decay {r : ℕ → ℕ} {c : ℝ} (hc : c < 1) (ht : SizeDecay c) :
    Centroid r c := by
  intro p hp' hu'
  have hp : 0 < p := by linarith
  have hu := hu'.trans hc
  obtain ⟨C,k,hC,hk,htail⟩ := ht p hp' hu'
  obtain ⟨B,hB,hm⟩ := uniform hp.le hu.le hC hk htail
  refine ⟨8*B,C/p^2,k,by positivity,by positivity,hk,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  obtain ⟨a,ha⟩ := represent hp hu (r n)
  refine ⟨takeCol n (r n) a,(top hp hu hn a).trans ?_,(low_bound hp hu ha).trans ?_⟩
  · rw [energy_eq hp hu ha]
    exact mul_le_mul_of_nonneg_left (hm _) (by norm_num)
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (htail _) (sq_nonneg _)
end AntTrial
#print axioms AntTrial.centroid_of_decay
#print AntTrial.SizeDecay
#print AntTrial.Tail
#print AntTrial.bad
#print AntTrial.Small
#print AntTrial.Exact
#print AntTrial.Reach
