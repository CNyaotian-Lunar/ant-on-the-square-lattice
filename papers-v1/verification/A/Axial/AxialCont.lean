import AxialUniform
open AntCycle AntTrial AntAbe Filter Classical Finset Real
open scoped Topology
noncomputable section
namespace Axis
theorem est_cont (q : Param) (m : ℕ) (hm : 0 < m) : ContinuousAt (fun p => estimate p m) q.p := by
  have hc : 0 < cost q m := (exp_pos _).trans_le (lower q m hm)
  unfold estimate
  apply ContinuousAt.div_const
  apply ContinuousAt.neg
  refine ContinuousAt.log ?_ ?_
  case refine_2 => exact hc.ne'
  apply continuousAt_const.mul
  unfold avg mass
  apply Continuous.continuousAt
  apply continuous_finset_sum
  intro x _
  apply Continuous.mul _ continuous_const
  apply continuous_finset_prod
  intro i _
  cases e : x i <;> simp [bit] <;> fun_prop
def inverse (p : ℝ) := if h : 0 < p ∧ p < 1 then zeta ⟨p,h.1,h.2⟩ else 0
theorem cont (p : ℝ) (hp : 0 < p) (hu : p < 1) : ContinuousAt inverse p := by
  let q := Param.mk p hp hu
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨m,h₁,h₂⟩ := ((uniform (p/2) (by positivity) (ε/3) (by positivity)).and
    (eventually_ge_atTop 1)).exists
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (est_cont q m h₂) (ε/3) (by positivity)
  refine ⟨min δ (min (p/2) (1-p)),by have : 0 < 1-p := (by linarith); positivity,?_⟩
  intro x hx
  rw [lt_min_iff,lt_min_iff] at hx
  have g := h hx.1
  rw [Real.dist_eq,abs_lt] at g
  rw [Real.dist_eq] at hx
  have hh := abs_lt.mp hx.2.1
  have hh' := abs_lt.mp hx.2.2
  have hxp : 0 < x := by linarith
  have hxu : x < 1 := by linarith
  have ex := abs_lt.mp (h₁ ⟨x,hxp,hxu⟩ (by dsimp; linarith))
  have ep := abs_lt.mp (h₁ q (by dsimp [q]; linarith))
  rw [Real.dist_eq,abs_lt,inverse,inverse,dif_pos ⟨hxp,hxu⟩,dif_pos ⟨hp,hu⟩]
  dsimp [q] at ex ep g
  constructor <;> linarith
end Axis
#print axioms Axis.cont


