import WindowEnergy
open AntCycle AntTrial AntAbe AntBK MeasureTheory Classical Finset Real
noncomputable section
namespace Axis
variable (q : Param) (S : Finset Plane) (a b : Plane)
theorem start_le : F q S a b ≤ q.p := by
  have e := prob_bits q.hp.le q.hu.le {a} true
  simp [bit] at e
  rw [F_eq]
  apply le_trans _ e.le
  exact measureReal_mono fun _ h => (Conn.start h).2
theorem absent (h : a ∉ S) : F q S a b = 0 := by
  rw [F_eq]
  have e : {w : Plane → Bool | Conn (fun i => i ∈ S ∧ w i = true) a b} = ∅ := by
    ext w
    simp only [Set.mem_setOf_eq,Set.notMem_empty,iff_false]
    exact fun t => h (Conn.start t).1
  rw [e]; simp
def jumps : Bool × Bool → Plane
  | (true,true) => (1,0)
  | (true,false) => (-1,0)
  | (false,true) => (0,1)
  | (false,false) => (0,-1)
theorem jump_exists (e : Near a b) (g : a ≠ b) : ∃ j, b = a + jumps j := by
  have k : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
    by_contra! t; exact g (Prod.ext t.1 t.2)
  unfold Near at e
  by_cases h : a.1 < b.1
  · exact ⟨(true,true),by ext <;> simp [jumps] <;> omega⟩
  by_cases l : b.1 < a.1
  · exact ⟨(true,false),by ext <;> simp [jumps] <;> omega⟩
  by_cases m : a.2 < b.2
  · exact ⟨(false,true),by ext <;> simp [jumps] <;> omega⟩
  exact ⟨(false,false),by ext <;> simp [jumps] <;> omega⟩
theorem first (h : a ≠ b) : F q S a b ≤ q.p * ∑ j, F q S (a+jumps j) b := by
  let D := fun j => Separate (access S a a) (access S (a+jumps j) b)
  have cover (w : ↥S → Bool) (g : access S a b w) : ∃ j ∈ univ, D j w := by
    cases Conn.simple g with
    | stay => contradiction
    | @step _ _ y _ t e k =>
      have tail := Simple.conn k
      obtain ⟨j,eq⟩ := jump_exists a y e (Ne.symm tail.start.2)
      refine ⟨j,mem_univ _,?_⟩
      unfold D
      rw [← eq]
      let u := fun i : ↥S => if i.val = a then w i else false
      let v := fun i : ↥S => if i.val = a then false else w i
      refine ⟨u,v,?_,?_,?_,.stay ?_,tail.mono ?_⟩
      · intro i; unfold u; split <;> first | exact le_rfl | exact Bool.false_le _
      · intro i; unfold v; split <;> first | exact le_rfl | exact Bool.false_le _
      · intro i; by_cases t : i.val = a <;> simp [u,v,t]
      · obtain ⟨ha,g⟩ := t
        exact ⟨ha,by simp [u,g]⟩
      · rintro i ⟨⟨hi,hh⟩,he⟩
        exact ⟨hi,by simp [v,he,hh]⟩
  apply (unionLe q S univ _ D cover).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  apply (bk q.hp.le q.hu.le (accessUp S a a) (accessUp S (a+jumps j) b) (D:=D j) (fun _ t => t)).trans
  apply mul_le_mul_of_nonneg_right (start_le q S a a)
  change 0 ≤ F q S _ _
  rw [F_eq]; exact measureReal_nonneg
end Axis
#print axioms Axis.first

