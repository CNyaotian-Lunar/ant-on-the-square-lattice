import RatSide
import Threshold
namespace Ant.Site
open Ant.BV Ant.Kaluza MeasureTheory
noncomputable section

def Control (l u : ℝ) (a : ℚ → ℕ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Set.Ioo l u) ∧ IntervalIntegrable g volume l u ∧
    ∀ q : ℚ, (q:ℝ) ∈ Set.Ioo l u → Moments (a q) ∧
      ∃ m : ℝ, 0 < m ∧ (∀ n, m ≤ a q n) ∧ -Real.log m ≤ g q

theorem fromControl
    (hu : Control pc 1 (fun q => primal (renewal q)))
    (hd : Control 0 pc (fun q => geom (renewal q) 1)) :
    HasSum series pc ∧ Summable (fun n => |series n|) := by
  obtain ⟨g,cg,ig,eg⟩ := hu
  obtain ⟨f,cf,if',ef⟩ := hd
  apply viaSides pc ⟨pcSpec.1,pcSpec.2.1⟩
  · apply ratSide (fun i => (contEval _).div_const _) g cg ig
    intro q hq
    obtain ⟨ma,m,hm,low,le⟩ := eg q hq
    have p : 0 < q := Rat.cast_pos.mp (pcSpec.1.trans_lt hq.1)
    refine ⟨_,_,m,by simp [primal],ma,diffA (renewal q),?_,hm,low,le⟩
    intro n
    change upperF n (q:ℝ) = _
    rw [upperF,densityRat n q p,actual,Kaluza.term]
  · apply ratSide (fun i => (continuous_const.sub (contEval _)).div_const _) f cf if'
    intro q hq
    obtain ⟨ma,m,hm,low,le⟩ := ef q hq
    have p : 0 < q := Rat.cast_pos.mp hq.1
    refine ⟨_,_,m,geomZero _ _,ma,diffB (renewal q),?_,hm,low,le⟩
    intro n
    change lowerF n (q:ℝ) = _
    rw [lowerF,paperDual q p n,Kaluza.term]
#print axioms fromControl
end
end Ant.Site
