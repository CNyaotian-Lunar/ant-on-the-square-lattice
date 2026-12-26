import CritArms
namespace Ant.Site
open Ant.BV
noncomputable section
theorem gainOfOpenArm (a : CritArm true) : OpenGain := by
  by_cases lo : 0 < pc
  · exact shellOpen (fromArm lo a)
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro n p l r
  exact (lo (l.trans r)).elim
theorem gainOfDarkArm (a : CritArm false) : DarkGain := by
  by_cases hi : pc < 1
  · exact shellDark (fromArm (sub_pos.mpr hi) a)
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro x n hn p l r
  exact (hi (l.trans r)).elim
theorem byTwoArms (a : CritArm true) (b : CritArm false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byGains (gainOfOpenArm a) (gainOfDarkArm b)
#print axioms byTwoArms
#check byTwoArms
end
end Ant.Site
