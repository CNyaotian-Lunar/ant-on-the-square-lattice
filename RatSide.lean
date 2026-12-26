import Integrated
import RatTransfer
import SlopeFacts
import DualExact
namespace Ant.BV
open Finset MeasureTheory Kaluza
noncomputable section

theorem ratSide {l u : ℝ} {f : ℕ → ℝ → ℝ}
    (cf : ∀ i, Continuous (f i)) (g : ℝ → ℝ)
    (cg : ContinuousOn g (Set.Ioo l u)) (ig : IntervalIntegrable g volume l u)
    (rat : ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo l u → ∃ (a : ℕ → ℝ) (r : ℕ → ℚ) (m : ℝ),
      a 0 = 1 ∧ Moments a ∧ (∀ i, (r i : ℝ) = a i - a (i+1)) ∧
      (∀ n, f n q = Kaluza.term r n) ∧ 0 < m ∧ (∀ n, m ≤ a n) ∧ -Real.log m ≤ g q) :
    Side l u f := by
  refine ⟨cf,?_,g,ig,?_⟩
  · intro x hx i
    constructor
    · apply transfer (f := fun _ => 0) continuousOn_const (cf i).continuousOn _ x hx
      intro q hq
      obtain ⟨a,r,m,norm,ma,diff,eq,_⟩ := rat q hq
      rw [eq]
      exact (termRule norm ma diff i).1
    · apply transfer (cf (i+1)).continuousOn (cf i).continuousOn _ x hx
      intro q hq
      obtain ⟨a,r,m,norm,ma,diff,eq,_⟩ := rat q hq
      rw [eq,eq]
      exact (termRule norm ma diff i).2
  · intro x hx n
    apply transfer (f := fun y => ∑ i ∈ range n, f i y)
      (continuous_finset_sum _ (fun i _ => cf i)).continuousOn cg _ x hx
    intro q hq
    obtain ⟨a,r,m,norm,ma,diff,eq,hm,low,le⟩ := rat q hq
    simp only [eq]
    exact (termBound norm ma diff n hm (low n)).trans le

#print axioms ratSide
end
end Ant.BV
