import HalfPower
namespace Ant.Site
open Real Ant.BV MeasureTheory
noncomputable section
def CritArm (b : Bool) := ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
  ∀ i : Point, ∀ d : ℕ, 0 < d → (d:ℝ)^α * prob critMark (spans b i d) ≤ C
theorem fromArm {b : Bool} (pos : 0 < massB critMark b) (a : CritArm b) : shellPower b := by
  obtain ⟨C,α,c,h,w⟩ := a
  let β := min α 1
  have e : 0 < β := lt_min h zero_lt_one
  let m := massB critMark b
  have l : 0 < m := pos
  refine ⟨pos,1/(4+C/m),β/2,by positivity,by positivity,?_⟩
  intro N hn
  obtain ⟨d,hd,g,t⟩ := halfScale hn e (min_le_right α 1)
  refine ⟨d,?_⟩
  intro i
  have dn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have f := t.trans (Real.rpow_le_rpow_of_exponent_le dn (min_le_left α 1))
  let P := prob critMark (spans b i d)
  have z : 0 ≤ P := measureReal_nonneg
  have j : (N:ℝ)^(β/2) * P / m ≤ C/m :=
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right f z).trans (w i d hd)) l.le
  rw [mul_assoc,one_div,inv_mul_le_iff₀ (by positivity : 0 < 4+C/m)]
  change (N:ℝ)^(β/2) * (2*d + N*(P/m)) ≤ (4+C/m)*N
  calc
    _ = 2*((N:ℝ)^(β/2)*d) + N*((N:ℝ)^(β/2)*P/m) := by ring
    _ ≤ 2*(2*(N:ℝ)) + N*(C/m) :=
      add_le_add (mul_le_mul_of_nonneg_left g (by norm_num)) (mul_le_mul_of_nonneg_left j (by positivity))
    _ = _ := by ring
theorem byCritArms (lo : 0 < pc) (hi : pc < 1) (a : CritArm true) (b : CritArm false) :
    HasSum series pc ∧ Summable (fun n => |series n|) :=
  byShells (fromArm lo a) (fromArm (sub_pos.mpr hi) b)
#print axioms byCritArms
end
end Ant.Site
