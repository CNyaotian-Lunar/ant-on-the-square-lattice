import PortReflect
namespace Ant.Site
open MeasureTheory Ant.BV
noncomputable section
theorem hookReflect (p : unitInterval) (b : Bool) (k w h : ℕ) :
    prob p (hookAt b k w h true ((h:ℤ)/2)) ≤ prob p (hookAt b k w h false ((h:ℤ)/2)) := by
  obtain ⟨s,a⟩ := (hookLikely p b k w h true ((h:ℤ)/2)).loc
  apply mapBound a (mirrorInj h)
  intro ω t
  rcases t with ⟨l,r,u,v,w'⟩|⟨l,i,j,c,d,u,v,w'⟩
  · exact .inl ⟨mirrorY h l,mirrorY h r,u,v,trailMap (mirrorStep h) (mirrorAxis _ _) w'⟩
  · simp only [if_true] at u
    exact .inr ⟨mirrorY h l,mirrorY h i,mirrorY h j,c,d,by simp only [mirrorY,Bool.false_eq_true,if_false]; omega,
      trailMap (mirrorStep h) (mirrorAxis _ _) v,trailMap (mirrorStep h) (mirrorOff _ _ _) w'⟩
def attachTop (b : Bool) := ∀ n : ℕ, 0 < n →
  prob critMark (viaPort b (2*n) (14*n) (17*n) true) *
  prob critMark (axisCross b (17*n) (18*n)) / 2 ≤
  prob critMark (hookAt b (2*n) (16*n) (17*n) true (((17*n:ℕ):ℤ)/2))
theorem attachStretch {b : Bool} (a : attachTop b)
    (r : UniformCross b 16 17) (s : UniformCross b 17 18) : UniformCross b 18 17 := by
  obtain ⟨A,h,u⟩ := r
  obtain ⟨B,l,v⟩ := s
  refine ⟨(A/2*B/2)*(A/2*B/2)*A,by positivity,?_⟩
  intro n hn
  have g := portHalf critMark b (2*n) (14*n) (17*n)
  rw [show 2*n+14*n = 16*n by omega] at g
  have w := (div_le_div_of_nonneg_right (mul_le_mul
    ((div_le_div_of_nonneg_right (u n hn) (by norm_num : (0:ℝ) ≤ 2)).trans g)
    (v n hn) l.le measureReal_nonneg) (by norm_num : (0:ℝ) ≤ 2)).trans (a n hn)
  have y := w.trans (hookReflect _ _ _ _ _)
  rw [show 18*n = 2*n+16*n by omega]
  exact (mul_le_mul (mul_le_mul w y (by positivity) measureReal_nonneg)
    (u n hn) h.le (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans (hookProb _ _ _ _ _ _)
theorem byAttach (a : ∀ b, attachTop b) : HasSum series pc ∧ Summable (fun n => |series n|) :=
  byFirstStretch fun b => attachStretch (a b)
#print axioms byAttach
end
end Ant.Site
