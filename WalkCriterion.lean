import JoinSite
import Growth
namespace Ant.Site
open Ant.BV Ant.Kaluza MeasureTheory
noncomputable section
def Means (q : ℚ) (n : ℕ) := 4 / (q:ℝ)^2 * (msd q n : ℝ)
def MomentLaw := ∀ q : ℚ, 0 < q → q < 1 →
    Moments (primal (renewal q)) ∧ Moments (geom (renewal q) 1)
def WalkBound (l u : ℝ) (condition : ℚ → ℝ → Prop) :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioo l u) ∧ IntervalIntegrable g volume l u ∧
    ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo l u → ∃ m : ℝ, 0 < m ∧ condition q m ∧ -Real.log m ≤ g q

theorem walkCriterion (lawM : MomentLaw)
    (escape : WalkBound pc 1 (fun q m => ∀ n : ℕ, n*m ≤ Means q n))
    (trap : WalkBound 0 pc (fun q m => ∀ n : ℕ, Means q n ≤ 1/m)) :
    HasSum series pc ∧ Summable (fun n => |series n|) := by
  apply fromControl
  · obtain ⟨g,cg,ig,e⟩ := escape
    refine ⟨g,cg,ig,?_⟩
    intro q hq
    obtain ⟨m,hm,low,le⟩ := e q hq
    have p : 0 < q := Rat.cast_pos.mp (pcSpec.1.trans_lt hq.1)
    have u : q < 1 := by exact_mod_cast hq.2
    have ma := (lawM q p u).1
    exact ⟨ma,m,hm,spreading q p ma m low,le⟩
  · obtain ⟨g,cg,ig,e⟩ := trap
    refine ⟨g,cg,ig,?_⟩
    intro q hq
    obtain ⟨m,hm,high,le⟩ := e q hq
    have p : 0 < q := Rat.cast_pos.mp hq.1
    have u : q < 1 := by exact_mod_cast hq.2.trans_le pcSpec.2.1
    obtain ⟨ma,mb⟩ := lawM q p u
    refine ⟨mb,m,hm,fun n => ?_,le⟩
    have h := trapped q p ma mb (1/m) high n
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hm,one_mul] at h
    exact h
#print axioms walkCriterion
end
end Ant.Site
