import ThreeSmall
open AntCycle AntTrial AntAbe MeasureTheory Axis Finset
noncomputable section
namespace Three
def five (x y : ℤ) : Ev :=
  {w | w (x+1,y) = true ∧
    ((w (x+2,y) = true ∧ w (x+3,y) = true) ∨
     (w (x+1,y+1) = true ∧ w (x+2,y+1) = true ∧ w (x+3,y+1) = true) ∨
     (w (x+1,y-1) = true ∧ w (x+2,y-1) = true ∧ w (x+3,y-1) = true) ∨
     (w (x+2,y) = true ∧ w (x+2,y+1) = true ∧ w (x+3,y+1) = true) ∨
     (w (x+2,y) = true ∧ w (x+2,y-1) = true ∧ w (x+3,y-1) = true))}
theorem exact_five (q : Param) (x y : ℤ) :
    (Q q.hp.le q.hu.le).real (five x y) = v q.p := by
  have e : five x y = run 1 x y := by
    ext w
    simp only [five,run,ask,Set.mem_union,Set.mem_inter_iff,Set.mem_diff,yes,Set.mem_setOf_eq,
      Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,Set.notMem_empty,
      Set.mem_univ,false_and,or_false,and_true]
    grind
  have h := (fresh q 1 x y).2 ∅ (by simp)
  rw [e]
  simpa [yes] using h
end Three
#print axioms Three.exact_five
#print axioms Three.strict
