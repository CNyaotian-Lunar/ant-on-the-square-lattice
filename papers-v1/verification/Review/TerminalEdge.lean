import TerminalMask
open Finset AntW AntCycle AntTrial OpenStep
noncomputable section
namespace LastStep

lemma near (d : Bool) : Near 0 (AntW.step d) := by
  cases d <;> norm_num [Near,AntW.step]

lemma shift (d : Bool) (s : Shape) :
    board (rhs d s) = AntTrial.view (board (lhs d s)) (AntW.step d) := by
  funext i
  have h : i ∈ AntFlow.view (AntW.step d) s ↔ i + AntW.step d ∈ s := by
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      simpa using hj
    · intro hi
      exact mem_image.mpr ⟨_,hi,add_sub_cancel_right _ _⟩
  simp only [board,AntTrial.view,rhs,lhs,mem_insert,h]
  congr 1
  simp [add_eq_zero_iff_eq_neg,or_left_comm,or_comm,or_assoc]

lemma shift_mem (d : Bool) (s : Shape) (i : Plane) :
    i ∈ comp (rhs d s) ↔ i + AntW.step d ∈ comp (lhs d s) := by
  rw [exact_comp,shift,exact_comp,reach_view (near d) (by simp [board]) (by simp [board,lhs])]

lemma shift_large (R : ℕ) (d : Bool) (s : Shape) :
    large R (rhs d s) ↔ large R (lhs d s) := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    exact ⟨_,(shift_mem d s x).mp hx,_,(shift_mem d s y).mp hy,
      by simpa [Axis.dist] using hxy⟩
  rintro ⟨x,hx,y,hy,hxy⟩
  refine ⟨x - AntW.step d,(shift_mem d s _).mpr (by simpa),y - AntW.step d,
    (shift_mem d s _).mpr (by simpa),?_⟩
  simpa [Axis.dist] using hxy

lemma center_edge (d : Bool) (s : Shape) :
    ((AntW.step d).1:ℝ) + (center (rhs d s) - center (lhs d s)) = 0 := by
  let n := (comp (rhs d s)).card + (comp (lhs d s)).card
  have ha : (comp (rhs d s)).card ≤ n := Nat.le_add_right _ _
  have hb : (comp (lhs d s)).card ≤ n := Nat.le_add_left _ _
  have hh := cancel_view (near d) (w := board (lhs d s))
    (by simp [board]) (by simp [board,lhs]) (show Small _ n from ⟨_,exact_comp _,hb⟩)
  rw [← shift,cen_eq (exact_comp _) ha,cen_eq (exact_comp _) hb] at hh
  exact hh

lemma Y_edge (R : ℕ) (d : Bool) (s : Shape) :
    Y R (mask R (rhs d s)) = Y R (mask R (lhs d s)) := by
  classical
  rw [Y_mask,Y_mask]
  simp only [shift_large]

lemma X_edge (R : ℕ) (d : Bool) (s : Shape) :
    ((AntW.step d).1:ℝ) + (X R (mask R (rhs d s)) - X R (mask R (lhs d s))) =
      ((AntW.step d).1:ℝ) * Y R (mask R (lhs d s)) := by
  rw [X_mask,X_mask,Y_edge]
  linear_combination (1-Y R (mask R (lhs d s))) * center_edge d s

#print axioms center_edge
#print axioms Y_edge
#print axioms X_edge
end LastStep

